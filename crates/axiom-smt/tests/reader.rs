use axiom_smt::reader::{
    ReadErrorKind, ReadOutcome, SExpr, SExprKind, SExprReader, Token, TokenKind, TokenReader,
};

fn item<T: std::fmt::Debug>(outcome: ReadOutcome<T>) -> T {
    match outcome {
        ReadOutcome::Item(value) => value,
        other => panic!("expected item, got {other:?}"),
    }
}

fn atom(form: &SExpr) -> &Token {
    match &form.kind {
        SExprKind::Atom(token) => token,
        SExprKind::List(_) => panic!("expected atom"),
    }
}

fn list(form: &SExpr) -> &[SExpr] {
    match &form.kind {
        SExprKind::List(children) => children,
        SExprKind::Atom(_) => panic!("expected list"),
    }
}

#[test]
fn complete_forms_arrive_before_eof_and_reading_continues() {
    let mut reader = SExprReader::new("stream.smt2");
    reader.feed(b"(a ").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"(b) ) (c)").unwrap();

    let first = item(reader.next_form().unwrap());
    assert_eq!(
        (first.span.source.as_ref(), first.span.start, first.span.end),
        ("stream.smt2", 0, 8)
    );
    let outer = list(&first);
    assert_eq!(outer.len(), 2);
    assert_eq!(atom(&outer[0]).text, "a");
    assert_eq!((outer[0].span.start, outer[0].span.end), (1, 2));
    assert_eq!((outer[1].span.start, outer[1].span.end), (3, 6));
    assert_eq!(atom(&list(&outer[1])[0]).text, "b");

    let second = item(reader.next_form().unwrap());
    assert_eq!((second.span.start, second.span.end), (9, 12));
    assert_eq!(atom(&list(&second)[0]).text, "c");
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.finish();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::Eof);
}

#[test]
fn byte_locations_survive_buffer_compaction() {
    let mut reader = SExprReader::new("long.smt2");
    let mut input = vec![b' '; 5000];
    input.extend_from_slice(b"()()");
    reader.feed(&input).unwrap();
    let first = item(reader.next_form().unwrap());
    let second = item(reader.next_form().unwrap());
    assert_eq!((first.span.start, first.span.end), (5000, 5002));
    assert_eq!((second.span.start, second.span.end), (5002, 5004));
}

#[test]
fn long_atoms_and_strings_resume_across_single_byte_feeds() {
    let mut reader = TokenReader::new("long-tokens.smt2");
    reader.feed(b"a").unwrap();
    assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    for _ in 0..8192 {
        reader.feed(b"b").unwrap();
        assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    }
    reader.feed(b" ").unwrap();
    let atom = item(reader.next_token().unwrap());
    assert_eq!(atom.kind, TokenKind::SimpleSymbol);
    assert_eq!(atom.text.len(), 8193);
    assert_eq!((atom.span.start, atom.span.end), (0, 8193));

    reader.feed(b"\"").unwrap();
    assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    for _ in 0..8192 {
        reader.feed(b"x").unwrap();
        assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    }
    reader.feed(b"\"").unwrap();
    assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b" ").unwrap();
    let string = item(reader.next_token().unwrap());
    assert_eq!(string.kind, TokenKind::String);
    assert_eq!(string.text.len(), 8192);
    assert_eq!((string.span.start, string.span.end), (8194, 16388));
}

#[test]
fn reserved_words_follow_the_smt_lib_lexicon() {
    let mut reader = TokenReader::new("reserved.smt2");
    reader
        .feed(b"define-funs-rec true Bool |assert| assert ")
        .unwrap();
    for (kind, spelling) in [
        (TokenKind::Reserved, "define-funs-rec"),
        (TokenKind::SimpleSymbol, "true"),
        (TokenKind::SimpleSymbol, "Bool"),
        (TokenKind::QuotedSymbol, "assert"),
        (TokenKind::Reserved, "assert"),
    ] {
        let token = item(reader.next_token().unwrap());
        assert_eq!((token.kind, token.text.as_str()), (kind, spelling));
    }
}

#[test]
fn tokens_keep_lexical_category_canonical_symbols_and_byte_spans() {
    let mut reader = TokenReader::new("tokens.smt2");
    reader
        .feed(b"|as| as |abc| abc :foo #b01 #xAf 0 12 1.20 -32")
        .unwrap();
    let expected = [
        (TokenKind::QuotedSymbol, "as", 0, 4),
        (TokenKind::Reserved, "as", 5, 7),
        (TokenKind::QuotedSymbol, "abc", 8, 13),
        (TokenKind::SimpleSymbol, "abc", 14, 17),
        (TokenKind::Keyword, ":foo", 18, 22),
        (TokenKind::Binary, "#b01", 23, 27),
        (TokenKind::Hexadecimal, "#xAf", 28, 32),
        (TokenKind::Numeral, "0", 33, 34),
        (TokenKind::Numeral, "12", 35, 37),
        (TokenKind::Decimal, "1.20", 38, 42),
    ];
    for (kind, spelling, start, end) in expected {
        let token = item(reader.next_token().unwrap());
        assert_eq!(token.kind, kind);
        assert_eq!(token.text, spelling);
        assert_eq!(
            (token.span.source.as_ref(), token.span.start, token.span.end),
            ("tokens.smt2", start, end)
        );
    }
    assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    reader.finish();
    let last = item(reader.next_token().unwrap());
    assert_eq!(
        (last.kind, last.text.as_str()),
        (TokenKind::SimpleSymbol, "-32")
    );
    assert_eq!((last.span.start, last.span.end), (43, 46));
    assert_eq!(reader.next_token().unwrap(), ReadOutcome::Eof);
}

#[test]
fn bare_tokens_can_cross_feeds_without_premature_classification() {
    let mut reader = SExprReader::new("split.smt2");
    reader.feed(b"\t(assert #b0").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"1 1.").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"25) ").unwrap();
    let form = item(reader.next_form().unwrap());
    assert_eq!((form.span.start, form.span.end), (1, 19));
    let children = list(&form);
    assert_eq!(
        (atom(&children[0]).kind, atom(&children[0]).text.as_str()),
        (TokenKind::Reserved, "assert")
    );
    assert_eq!(
        (atom(&children[1]).kind, atom(&children[1]).text.as_str()),
        (TokenKind::Binary, "#b01")
    );
    assert_eq!((children[1].span.start, children[1].span.end), (9, 13));
    assert_eq!(
        (atom(&children[2]).kind, atom(&children[2]).text.as_str()),
        (TokenKind::Decimal, "1.25")
    );
    assert_eq!((children[2].span.start, children[2].span.end), (14, 18));
}

#[test]
fn split_string_quote_comment_and_crlf_preserve_data() {
    let mut reader = SExprReader::new("chunks.smt2");
    reader.feed(b"; preface\r").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"\n(\"a\"").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"\"b;\\c\" |q;").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"x|) ; tail\r").unwrap();
    let form = item(reader.next_form().unwrap());
    assert_eq!((form.span.start, form.span.end), (11, 28));
    let children = list(&form);
    assert_eq!(children.len(), 2);
    assert_eq!(
        (atom(&children[0]).kind, atom(&children[0]).text.as_str()),
        (TokenKind::String, "a\"b;\\c")
    );
    assert_eq!((children[0].span.start, children[0].span.end), (12, 21));
    assert_eq!(
        (atom(&children[1]).kind, atom(&children[1]).text.as_str()),
        (TokenKind::QuotedSymbol, "q;x")
    );
    assert_eq!((children[1].span.start, children[1].span.end), (22, 27));
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(b"\n()").unwrap();
    let empty = item(reader.next_form().unwrap());
    assert!(list(&empty).is_empty());
    assert_eq!((empty.span.start, empty.span.end), (37, 39));
}

#[test]
fn utf8_inside_literals_and_comments_keeps_byte_offsets() {
    let mut reader = SExprReader::new("unicode.smt2");
    reader.feed(b"; ").unwrap();
    reader.feed(&[0xC3]).unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(&[0xA9]).unwrap();
    reader.feed(b"\n(").unwrap();
    reader.feed(&[b'|', 0xCE]).unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader
        .feed(&[0xBB, b'|', b' ', b'"', 0xC3, 0xA9, b'"', b')'])
        .unwrap();
    let form = item(reader.next_form().unwrap());
    assert_eq!((form.span.start, form.span.end), (5, 16));
    let children = list(&form);
    assert_eq!(atom(&children[0]).text, "λ");
    assert_eq!((children[0].span.start, children[0].span.end), (6, 10));
    assert_eq!(atom(&children[1]).text, "é");
    assert_eq!((children[1].span.start, children[1].span.end), (11, 15));
}

#[test]
fn utf8_above_ascii_is_accepted_in_literals() {
    let mut reader = TokenReader::new("utf8.smt2");
    reader.feed("\"\u{85}\"".as_bytes()).unwrap();
    reader.finish();
    let token = item(reader.next_token().unwrap());
    assert_eq!(
        (token.kind, token.text.as_str()),
        (TokenKind::String, "\u{85}")
    );
    assert_eq!((token.span.start, token.span.end), (0, 4));
}

#[test]
fn deep_lists_are_assembled_without_recursive_descent() {
    let depth = 2048;
    let mut reader = SExprReader::new("deep.smt2");
    reader.feed("(".repeat(depth).as_bytes()).unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.feed(")".repeat(depth).as_bytes()).unwrap();
    let form = item(reader.next_form().unwrap());
    assert_eq!((form.span.start, form.span.end), (0, depth * 2));
    let mut current = &form;
    for _ in 1..depth {
        let children = list(current);
        assert_eq!(children.len(), 1);
        current = &children[0];
    }
    assert!(list(current).is_empty());
}

#[test]
fn deep_forms_clone_compare_format_and_teardown_on_small_stack() {
    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(|| {
            let depth = 5_000;
            let source = format!("{}true{}", "(".repeat(depth), ")".repeat(depth));
            let mut reader = SExprReader::new("deep.smt2");
            reader.feed(source.as_bytes()).unwrap();
            reader.finish();
            let form = item(reader.next_form().unwrap());
            let copy = form.clone();
            let kind_copy = form.kind.clone();
            assert!(form == copy);
            assert!(form.kind == copy.kind);
            assert!(form.kind == kind_copy);
            assert_eq!(format!("{form:?}"), format!("{copy:?}"));
            assert!(format!("{:?}", form.kind).contains("true"));

            let other = source.replacen("true", "false", 1);
            let mut reader = SExprReader::new("deep.smt2");
            reader.feed(other.as_bytes()).unwrap();
            reader.finish();
            let changed = item(reader.next_form().unwrap());
            assert!(form != changed);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn malformed_deep_reader_teardown_keeps_located_error_on_small_stack() {
    std::thread::Builder::new()
        .stack_size(64 * 1024)
        .spawn(|| {
            let depth = 5_000;
            let mut reader = SExprReader::new("malformed.smt2");
            reader.feed("(".repeat(depth).as_bytes()).unwrap();
            reader.finish();
            let error = reader.next_form().unwrap_err();
            assert_eq!(error.kind, ReadErrorKind::UnterminatedList);
            assert_eq!((error.span.start, error.span.end), (0, 1));
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn malformed_lexemes_have_exact_error_ranges() {
    let cases: &[(&[u8], ReadErrorKind, usize, usize)] = &[
        (b"01 ", ReadErrorKind::InvalidNumeral, 0, 2),
        (b"1a ", ReadErrorKind::InvalidNumeral, 0, 2),
        (b"1. ", ReadErrorKind::InvalidDecimal, 0, 2),
        (b"1.2a ", ReadErrorKind::InvalidDecimal, 0, 4),
        (b"#b102 ", ReadErrorKind::InvalidBinary, 0, 5),
        (b"#xG ", ReadErrorKind::InvalidHexadecimal, 0, 3),
        (b": ", ReadErrorKind::InvalidKeyword, 0, 1),
        (b":2 ", ReadErrorKind::InvalidKeyword, 0, 2),
        (b"|a\\b|", ReadErrorKind::InvalidSymbol, 2, 3),
        (b"a\\b ", ReadErrorKind::InvalidSymbol, 0, 3),
        (b"\"a\x07\"", ReadErrorKind::InvalidCharacter, 2, 3),
    ];
    for &(source, kind, start, end) in cases {
        let mut reader = TokenReader::new("bad.smt2");
        reader.feed(source).unwrap();
        reader.finish();
        let error = reader.next_token().unwrap_err();
        assert_eq!(
            (
                error.kind,
                error.span.source.as_ref(),
                error.span.start,
                error.span.end
            ),
            (kind, "bad.smt2", start, end),
            "{source:?}"
        );
    }
}

#[test]
fn malformed_and_incomplete_forms_are_distinct() {
    let mut reader = SExprReader::new("bad.smt2");
    reader.feed(b"(a").unwrap();
    assert_eq!(reader.next_form().unwrap(), ReadOutcome::NeedMore);
    reader.finish();
    assert_eq!(
        reader.next_form().unwrap_err().kind,
        ReadErrorKind::UnterminatedList
    );
    let mut reader = SExprReader::new("bad.smt2");
    reader.feed(b"(a ").unwrap();
    reader.finish();
    let error = reader.next_form().unwrap_err();
    assert_eq!(
        (error.kind, error.span.start, error.span.end),
        (ReadErrorKind::UnterminatedList, 0, 1)
    );

    let mut reader = SExprReader::new("bad.smt2");
    reader.feed(b"() )").unwrap();
    assert!(list(&item(reader.next_form().unwrap())).is_empty());
    let error = reader.next_form().unwrap_err();
    assert_eq!(
        (error.kind, error.span.start, error.span.end),
        (ReadErrorKind::UnexpectedCloseParen, 3, 4)
    );
}

#[test]
fn unterminated_literals_and_invalid_utf8_are_explicit() {
    for (source, kind) in [
        (b"\"open".as_slice(), ReadErrorKind::UnterminatedString),
        (b"|open".as_slice(), ReadErrorKind::UnterminatedQuotedSymbol),
    ] {
        let mut reader = TokenReader::new("incomplete.smt2");
        reader.feed(source).unwrap();
        assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
        reader.finish();
        let error = reader.next_token().unwrap_err();
        assert_eq!(
            (error.kind, error.span.start, error.span.end),
            (kind, 0, source.len())
        );
    }

    let mut reader = TokenReader::new("encoding.smt2");
    reader.feed(b"(\"").unwrap();
    reader.feed(&[0xC3]).unwrap();
    assert_eq!(
        item(reader.next_token().unwrap()).kind,
        TokenKind::OpenParen
    );
    assert_eq!(reader.next_token().unwrap(), ReadOutcome::NeedMore);
    reader.feed(&[0x28]).unwrap();
    let error = reader.next_token().unwrap_err();
    assert_eq!(
        (error.kind, error.span.start, error.span.end),
        (ReadErrorKind::InvalidEncoding, 2, 4)
    );

    let mut reader = TokenReader::new("encoding.smt2");
    reader.feed(&[0xC3]).unwrap();
    reader.finish();
    let error = reader.next_token().unwrap_err();
    assert_eq!(
        (error.kind, error.span.start, error.span.end),
        (ReadErrorKind::InvalidEncoding, 0, 1)
    );

    let mut reader = TokenReader::new("encoding.smt2");
    reader.feed(&[0xE0, 0x28]).unwrap();
    let error = reader.next_token().unwrap_err();
    assert_eq!(
        (error.kind, error.span.start, error.span.end),
        (ReadErrorKind::InvalidEncoding, 0, 2)
    );
}
