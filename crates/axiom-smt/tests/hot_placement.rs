//! Placement of the SAT propagation function in the linked binaries.
#![cfg(target_os = "linux")]

use std::fs;

const PAGE: u64 = 4096;
/// The output section `hot-text.ld` creates, and where it starts the function within it.
const SECTION: &str = ".text.hot.propagate";
const PAGE_OFFSET: u64 = 32;
// ELF64 layout: file header, section header and symbol table entry fields used below.
const ELF64_LITTLE_ENDIAN: &[u8] = b"\x7fELF\x02\x01";
const HEADER_SECTION_TABLE: usize = 0x28;
const HEADER_SECTION_ENTRY_SIZE: usize = 0x3a;
const HEADER_SECTION_COUNT: usize = 0x3c;
const HEADER_SECTION_NAMES: usize = 0x3e;
const SECTION_NAME: usize = 0x00;
const SECTION_TYPE: usize = 0x04;
const SECTION_ADDRESS: usize = 0x10;
const SECTION_OFFSET: usize = 0x18;
const SECTION_SIZE: usize = 0x20;
const SECTION_LINK: usize = 0x28;
const SECTION_TYPE_SYMBOLS: u64 = 2;
const SYMBOL_ENTRY_SIZE: usize = 24;
const SYMBOL_NAME: usize = 0;
const SYMBOL_INFO: usize = 4;
const SYMBOL_SECTION: usize = 6;
const SYMBOL_VALUE: usize = 8;
const SYMBOL_TYPE_FUNCTION: u8 = 2;

fn field(bytes: &[u8], at: usize, width: usize) -> u64 {
    let mut value = [0; 8];
    value[..width].copy_from_slice(&bytes[at..at + width]);
    u64::from_le_bytes(value)
}

fn section_bytes<'a>(file: &'a [u8], header: &[u8]) -> &'a [u8] {
    let offset = field(header, SECTION_OFFSET, 8) as usize;
    &file[offset..offset + field(header, SECTION_SIZE, 8) as usize]
}

/// The NUL-terminated string at `at` in a string table.
fn string(table: &[u8], at: usize) -> &str {
    let bytes = &table[at..];
    std::str::from_utf8(&bytes[..bytes.iter().position(|&byte| byte == 0).unwrap()]).unwrap()
}

/// An output section's bounds and the function symbols it holds, as mangled name and address.
struct Section {
    start: u64,
    end: u64,
    functions: Vec<(String, u64)>,
}

/// The output section called `name`, if the binary has one.
fn section(path: &str, name: &str) -> Option<Section> {
    let file = fs::read(path).unwrap();
    assert!(
        file.starts_with(ELF64_LITTLE_ENDIAN),
        "{path}: not a 64-bit little-endian ELF file"
    );
    let table = field(&file, HEADER_SECTION_TABLE, 8) as usize;
    let entry_size = field(&file, HEADER_SECTION_ENTRY_SIZE, 2) as usize;
    let count = field(&file, HEADER_SECTION_COUNT, 2) as usize;
    let header = |index: usize| &file[table + index * entry_size..table + (index + 1) * entry_size];
    let names = section_bytes(
        &file,
        header(field(&file, HEADER_SECTION_NAMES, 2) as usize),
    );
    let wanted = (0..count)
        .find(|&index| string(names, field(header(index), SECTION_NAME, 4) as usize) == name)?;
    let mut functions = Vec::new();
    for index in 0..count {
        if field(header(index), SECTION_TYPE, 4) != SECTION_TYPE_SYMBOLS {
            continue;
        }
        let symbol_names = section_bytes(
            &file,
            header(field(header(index), SECTION_LINK, 4) as usize),
        );
        for symbol in section_bytes(&file, header(index)).chunks_exact(SYMBOL_ENTRY_SIZE) {
            if symbol[SYMBOL_INFO] & 0xf == SYMBOL_TYPE_FUNCTION
                && field(symbol, SYMBOL_SECTION, 2) as usize == wanted
            {
                let symbol_name = string(symbol_names, field(symbol, SYMBOL_NAME, 4) as usize);
                functions.push((symbol_name.to_owned(), field(symbol, SYMBOL_VALUE, 8)));
            }
        }
    }
    let start = field(header(wanted), SECTION_ADDRESS, 8);
    Some(Section {
        start,
        end: start + field(header(wanted), SECTION_SIZE, 8),
        functions,
    })
}

/// Whether a mangled name's path ends in the method `propagate` of an `impl Solver`: only the legacy hash or the v0
/// instantiating crate follows the name, so closures and helpers of the `propagate` module do not match.
fn is_propagation(symbol: &str) -> bool {
    symbol.contains("Solver")
        && symbol
            .rsplit_once("9propagate")
            .is_some_and(|(_, tail)| tail.starts_with("17h") || tail.starts_with(['B', 'C']))
}

#[test]
fn propagation_sits_alone_at_a_fixed_page_offset_in_every_binary() {
    for binary in [
        env!("CARGO_BIN_EXE_axiom-smt"),
        env!("CARGO_BIN_EXE_axiom-sat"),
    ] {
        let Some(Section {
            start,
            end,
            functions,
        }) = section(binary, SECTION)
        else {
            panic!(
                "{binary}: no {SECTION} output section: the linker did not apply `hot-text.ld`, which `build.rs` \
                 passes to the binaries and GNU ld and LLD accept"
            );
        };
        let [(name, address)] = &functions[..] else {
            panic!(
                "{binary}: {SECTION} must hold one function and holds {functions:x?}: `hot-text.ld` fixes the offset \
                 of the first function only, so a second `Solver::propagate` instantiation or another function \
                 there is unplaced; an empty list means stripped symbols, or a `Solver::propagate` that lost its \
                 `link_section` or was inlined into its callers"
            );
        };
        assert!(
            is_propagation(name),
            "{binary}: {SECTION} holds {name}, not `Solver::propagate`"
        );
        assert_eq!(start % PAGE, 0, "{binary}: {SECTION} starts at {start:#x}");
        assert_eq!(
            address - start,
            PAGE_OFFSET,
            "{binary}: propagation at {address:#x} in the section at {start:#x}"
        );
        assert_eq!(end % PAGE, 0, "{binary}: {SECTION} ends at {end:#x}");
    }
}
