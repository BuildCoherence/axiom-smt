//! Readers for the reference fixture's formats: a gzip member (RFC 1952) inflated per RFC 1951,
//! and the JSON subset the fixture documents use.

/// Reads bits least significant first, as deflate stores them.
struct Bits<'a> {
    data: &'a [u8],
    position: usize,
    buffer: u32,
    count: u32,
}

impl Bits<'_> {
    fn take(&mut self, wanted: u32) -> Result<u32, String> {
        while self.count < wanted {
            let byte = *self
                .data
                .get(self.position)
                .ok_or("truncated deflate stream")?;
            self.position += 1;
            self.buffer |= u32::from(byte) << self.count;
            self.count += 8;
        }
        let value = self.buffer & ((1u32 << wanted) - 1);
        self.buffer >>= wanted;
        self.count -= wanted;
        Ok(value)
    }

    fn align(&mut self) {
        self.buffer = 0;
        self.count = 0;
    }
}

/// A canonical Huffman code: the number of codes of each length and the symbols in code order.
struct Huffman {
    counts: [u16; 16],
    symbols: Vec<u16>,
}

impl Huffman {
    fn new(lengths: &[u8]) -> Self {
        let mut counts = [0u16; 16];
        for &length in lengths {
            counts[usize::from(length)] += 1;
        }
        counts[0] = 0;
        let mut offsets = [0u16; 16];
        for length in 1..16 {
            offsets[length] = offsets[length - 1] + counts[length - 1];
        }
        let mut symbols = vec![0u16; lengths.len()];
        for (symbol, &length) in lengths.iter().enumerate() {
            if length != 0 {
                let slot = &mut offsets[usize::from(length)];
                symbols[usize::from(*slot)] = u16::try_from(symbol).expect("deflate alphabet");
                *slot += 1;
            }
        }
        Self { counts, symbols }
    }

    fn decode(&self, bits: &mut Bits<'_>) -> Result<u16, String> {
        let (mut code, mut first, mut index) = (0i32, 0i32, 0i32);
        for length in 1..16 {
            code |= i32::try_from(bits.take(1)?).expect("one bit");
            let count = i32::from(self.counts[length]);
            if code - count < first {
                let at = usize::try_from(index + code - first).map_err(|e| e.to_string())?;
                return self
                    .symbols
                    .get(at)
                    .copied()
                    .ok_or("bad Huffman code".into());
            }
            index += count;
            first = (first + count) << 1;
            code <<= 1;
        }
        Err("bad Huffman code".into())
    }
}

const LENGTH_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];
const LENGTH_EXTRA: [u32; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DISTANCE_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DISTANCE_EXTRA: [u32; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const CODE_LENGTH_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

fn table_index(bits: &mut Bits<'_>, count: u32) -> Result<usize, String> {
    usize::try_from(bits.take(count)?).map_err(|e| e.to_string())
}

fn dynamic_codes(bits: &mut Bits<'_>) -> Result<(Huffman, Huffman), String> {
    let literals = table_index(bits, 5)? + 257;
    let distances = table_index(bits, 5)? + 1;
    let code_lengths = table_index(bits, 4)? + 4;
    let mut lengths = [0u8; 19];
    for &slot in &CODE_LENGTH_ORDER[..code_lengths] {
        lengths[slot] = u8::try_from(bits.take(3)?).expect("three bits");
    }
    let code = Huffman::new(&lengths);
    let mut all = Vec::with_capacity(literals + distances);
    while all.len() < literals + distances {
        let symbol = code.decode(bits)?;
        let (value, repeat) = match symbol {
            0..=15 => (u8::try_from(symbol).expect("code length"), 1),
            16 => (
                *all.last().ok_or("repeat with no length")?,
                3 + table_index(bits, 2)?,
            ),
            17 => (0, 3 + table_index(bits, 3)?),
            _ => (0, 11 + table_index(bits, 7)?),
        };
        all.extend(std::iter::repeat_n(value, repeat));
    }
    if all.len() != literals + distances {
        return Err("code lengths overrun".into());
    }
    Ok((
        Huffman::new(&all[..literals]),
        Huffman::new(&all[literals..]),
    ))
}

fn fixed_codes() -> (Huffman, Huffman) {
    let mut literals = [8u8; 288];
    literals[144..256].fill(9);
    literals[256..280].fill(7);
    (Huffman::new(&literals), Huffman::new(&[5u8; 30]))
}

fn inflate(data: &[u8]) -> Result<Vec<u8>, String> {
    let mut bits = Bits {
        data,
        position: 0,
        buffer: 0,
        count: 0,
    };
    let mut out = Vec::new();
    loop {
        let last = bits.take(1)? == 1;
        match bits.take(2)? {
            0 => {
                bits.align();
                let at = bits.position;
                let header = data.get(at..at + 4).ok_or("truncated stored block")?;
                let length = usize::from(u16::from_le_bytes([header[0], header[1]]));
                let stored = data
                    .get(at + 4..at + 4 + length)
                    .ok_or("truncated stored block")?;
                out.extend_from_slice(stored);
                bits.position = at + 4 + length;
            }
            kind @ (1 | 2) => {
                let (literals, distances) = if kind == 1 {
                    fixed_codes()
                } else {
                    dynamic_codes(&mut bits)?
                };
                loop {
                    let symbol = literals.decode(&mut bits)?;
                    match symbol {
                        0..=255 => out.push(u8::try_from(symbol).expect("literal")),
                        256 => break,
                        _ => {
                            let index = usize::from(symbol - 257);
                            let extra = *LENGTH_EXTRA.get(index).ok_or("bad length code")?;
                            let length = usize::from(LENGTH_BASE[index])
                                + usize::try_from(bits.take(extra)?).map_err(|e| e.to_string())?;
                            let index = usize::from(distances.decode(&mut bits)?);
                            let extra = *DISTANCE_EXTRA.get(index).ok_or("bad distance code")?;
                            let distance = usize::from(DISTANCE_BASE[index])
                                + usize::try_from(bits.take(extra)?).map_err(|e| e.to_string())?;
                            let start = out
                                .len()
                                .checked_sub(distance)
                                .ok_or("distance before the start")?;
                            for offset in 0..length {
                                out.push(out[start + offset]);
                            }
                        }
                    }
                }
            }
            _ => return Err("reserved block type".into()),
        }
        if last {
            return Ok(out);
        }
    }
}

/// The contents of a single-member gzip file, its length checked against the trailer.
pub(super) fn gunzip(data: &[u8]) -> Result<Vec<u8>, String> {
    if data.len() < 18 || data[..3] != [0x1f, 0x8b, 8] {
        return Err("not a deflate gzip member".into());
    }
    let flags = data[3];
    let mut at = 10;
    if flags & 4 != 0 {
        let extra = data.get(at..at + 2).ok_or("truncated gzip header")?;
        at += 2 + usize::from(u16::from_le_bytes([extra[0], extra[1]]));
    }
    for flag in [8u8, 16] {
        if flags & flag != 0 {
            let end = data[at..]
                .iter()
                .position(|&byte| byte == 0)
                .ok_or("truncated gzip header")?;
            at += end + 1;
        }
    }
    if flags & 2 != 0 {
        at += 2;
    }
    let body = data
        .get(at..data.len() - 8)
        .ok_or("truncated gzip member")?;
    let out = inflate(body)?;
    let trailer = &data[data.len() - 4..];
    let size = u32::from_le_bytes([trailer[0], trailer[1], trailer[2], trailer[3]]);
    if u32::try_from(out.len() % (1usize << 32)).ok() != Some(size) {
        return Err("gzip length mismatch".into());
    }
    Ok(out)
}

/// A JSON value of the fixture documents.
#[derive(Debug)]
pub(super) enum Json {
    Null,
    Bool(bool),
    Number(i64),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    pub(super) fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Object(fields) => fields
                .iter()
                .find(|(name, _)| name == key)
                .map(|(_, value)| value),
            _ => None,
        }
    }
}

/// Parses one JSON document.
pub(super) fn parse_json(text: &str) -> Result<Json, String> {
    let mut parser = Parser {
        bytes: text.as_bytes(),
        at: 0,
    };
    let value = parser.value()?;
    parser.skip();
    if parser.at != parser.bytes.len() {
        return Err("trailing JSON text".into());
    }
    Ok(value)
}

struct Parser<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    fn skip(&mut self) {
        while self.bytes.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }

    fn eat(&mut self, byte: u8) -> bool {
        self.skip();
        let found = self.bytes.get(self.at) == Some(&byte);
        if found {
            self.at += 1;
        }
        found
    }

    fn literal(&mut self, word: &str, value: Json) -> Result<Json, String> {
        let end = self.at + word.len();
        if self.bytes.get(self.at..end) != Some(word.as_bytes()) {
            return Err("bad JSON literal".into());
        }
        self.at = end;
        Ok(value)
    }

    fn value(&mut self) -> Result<Json, String> {
        self.skip();
        match self.bytes.get(self.at).ok_or("truncated JSON")? {
            b'{' => {
                self.at += 1;
                let mut fields = Vec::new();
                if !self.eat(b'}') {
                    loop {
                        self.skip();
                        let key = self.text()?;
                        if !self.eat(b':') {
                            return Err("expected a colon".into());
                        }
                        fields.push((key, self.value()?));
                        if self.eat(b'}') {
                            break;
                        }
                        if !self.eat(b',') {
                            return Err("expected a comma".into());
                        }
                    }
                }
                Ok(Json::Object(fields))
            }
            b'[' => {
                self.at += 1;
                let mut items = Vec::new();
                if !self.eat(b']') {
                    loop {
                        items.push(self.value()?);
                        if self.eat(b']') {
                            break;
                        }
                        if !self.eat(b',') {
                            return Err("expected a comma".into());
                        }
                    }
                }
                Ok(Json::List(items))
            }
            b'"' => Ok(Json::Text(self.text()?)),
            b't' => self.literal("true", Json::Bool(true)),
            b'f' => self.literal("false", Json::Bool(false)),
            b'n' => self.literal("null", Json::Null),
            _ => {
                let start = self.at;
                while self
                    .bytes
                    .get(self.at)
                    .is_some_and(|byte| byte.is_ascii_digit() || *byte == b'-')
                {
                    self.at += 1;
                }
                let digits = std::str::from_utf8(&self.bytes[start..self.at]).expect("ascii");
                digits
                    .parse()
                    .map(Json::Number)
                    .map_err(|_| "bad JSON number".into())
            }
        }
    }

    fn text(&mut self) -> Result<String, String> {
        if self.bytes.get(self.at) != Some(&b'"') {
            return Err("expected a string".into());
        }
        self.at += 1;
        let mut out = Vec::new();
        loop {
            let byte = *self.bytes.get(self.at).ok_or("truncated string")?;
            self.at += 1;
            match byte {
                b'"' => return String::from_utf8(out).map_err(|e| e.to_string()),
                b'\\' => {
                    let escaped = *self.bytes.get(self.at).ok_or("truncated escape")?;
                    self.at += 1;
                    match escaped {
                        b'n' => out.push(b'\n'),
                        b't' => out.push(b'\t'),
                        b'"' | b'\\' | b'/' => out.push(escaped),
                        _ => return Err("unsupported JSON escape".into()),
                    }
                }
                _ => out.push(byte),
            }
        }
    }
}
