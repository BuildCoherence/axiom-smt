import re
import zlib


class DecodeError(ValueError):
    pass


def decode_string(data: bytes) -> str:
    if data.startswith((b'\xfe\xff', b'\xff\xfe')):
        return data.decode('utf-16')
    return data.decode('latin-1')


def tokens(data: bytes):
    pos = 0
    while pos < len(data):
        char = data[pos]
        if char in b' \r\n\t\f\x00':
            pos += 1
        elif char == 37:
            end = data.find(b'\n', pos)
            pos = len(data) if end < 0 else end + 1
        elif char == 40:
            pos += 1
            depth = 1
            text = bytearray()
            while pos < len(data) and depth:
                char = data[pos]
                pos += 1
                if char == 92:
                    if pos == len(data):
                        raise DecodeError()
                    char = data[pos]
                    pos += 1
                    escapes = {110: 10, 114: 13, 116: 9, 98: 8, 102: 12}
                    if char in escapes:
                        text.append(escapes[char])
                    elif char in b'\r\n':
                        if char == 13 and data[pos:pos + 1] == b'\n':
                            pos += 1
                    elif 48 <= char <= 55:
                        octal = bytes([char])
                        for _ in range(2):
                            if pos < len(data) and 48 <= data[pos] <= 55:
                                octal += bytes([data[pos]])
                                pos += 1
                        text.append(int(octal, 8) & 255)
                    else:
                        text.append(char)
                elif char == 40:
                    depth += 1
                    text.append(char)
                elif char == 41:
                    depth -= 1
                    if depth:
                        text.append(char)
                else:
                    text.append(char)
            if depth:
                raise DecodeError()
            yield 'string', decode_string(bytes(text))
        elif data[pos:pos + 2] in (b'<<', b'>>'):
            yield 'word', data[pos:pos + 2].decode('ascii')
            pos += 2
        elif char == 60:
            end = data.find(b'>', pos + 1)
            if end < 0:
                raise DecodeError()
            text = re.sub(rb'\s+', b'', data[pos + 1:end])
            if len(text) % 2:
                text += b'0'
            try:
                yield 'string', decode_string(bytes.fromhex(text.decode('ascii')))
            except (ValueError, UnicodeError) as exc:
                raise DecodeError() from exc
            pos = end + 1
        elif char in b'[]':
            yield 'delimiter', chr(char)
            pos += 1
        else:
            start = pos
            pos += 1
            while pos < len(data) and data[pos] not in b' \r\n\t\f\x00()<>[]{}/%':
                pos += 1
            yield 'word', data[start:pos].decode('latin-1')


def pdf_text(data: bytes) -> str:
    strings = []
    arrays = []
    for kind, value in tokens(data):
        if kind == 'delimiter' and value == '[':
            arrays.append([])
        elif kind == 'delimiter' and value == ']':
            if arrays:
                strings.append(''.join(arrays.pop()))
        elif kind == 'string':
            strings.append(value)
            if arrays:
                arrays[-1].append(value)
    if arrays:
        raise DecodeError()
    return '\n'.join(strings)


def stream_dictionary(header: bytes) -> list:
    stack = []
    last = None
    for kind, value in tokens(header):
        if (kind, value) == ('word', '<<'):
            stack.append([])
        elif (kind, value) == ('word', '>>'):
            if not stack:
                raise DecodeError()
            current = stack.pop()
            if stack:
                stack[-1].append(('dictionary', current))
            else:
                last = current
        elif stack:
            stack[-1].append((kind, value))
    if stack or last is None:
        raise DecodeError()
    return last


def field(dictionary: list, name: str) -> list:
    indices = [index for index, token in enumerate(dictionary) if token == ('word', name)]
    if len(indices) > 1:
        raise DecodeError()
    return dictionary[indices[0] + 1:] if indices else []


def pdf_chunks(data: bytes) -> list[bytes]:
    chunks = []
    outside = bytearray()
    cursor = 0
    while match := re.search(rb'\bstream[ \t]*(?:\r\n|\n|\r)', data[cursor:]):
        start = cursor + match.start()
        payload = cursor + match.end()
        header = data[cursor:start]
        outside.extend(header)
        dictionary = stream_dictionary(header)
        length = field(dictionary, '/Length')
        if length:
            if length[0][0] != 'word' or not length[0][1].isdigit():
                raise DecodeError()
            size = int(length[0][1])
            if len(length) > 2 and length[2] == ('word', 'R'):
                if length[1][0] != 'word' or not length[1][1].isdigit():
                    raise DecodeError()
                indirect = re.search(rb'\b' + str(size).encode() + rb'\s+' + length[1][1].encode() + rb'\s+obj\s+(\d+)\s+endobj\b', data)
                if not indirect:
                    raise DecodeError()
                size = int(indirect[1])
            marker = re.match(rb'\s*endstream\b', data[payload + size:])
            if not marker:
                raise DecodeError()
            end = payload + size + marker.end() - len(b'endstream')
            content = data[payload:payload + size]
        else:
            end = data.find(b'endstream', payload)
            if end < 0:
                raise DecodeError()
            content = data[payload:end]
        filters = field(dictionary, '/Filter')
        if filters:
            if filters[0] == ('delimiter', '['):
                if filters[:3] != [('delimiter', '['), ('word', '/FlateDecode'), ('delimiter', ']')]:
                    raise DecodeError()
            elif filters[0] != ('word', '/FlateDecode'):
                raise DecodeError()
            parameters = field(dictionary, '/DecodeParms')
            if parameters and parameters[0] != ('word', 'null'):
                if parameters[0][0] != 'dictionary':
                    raise DecodeError()
                predictor = field(parameters[0][1], '/Predictor')
                if predictor and predictor[0] != ('word', '1'):
                    raise DecodeError()
            try:
                decoder = zlib.decompressobj()
                content = decoder.decompress(content) + decoder.flush()
                if not decoder.eof or decoder.unused_data.strip(b'\r\n \t'):
                    raise DecodeError()
            except zlib.error as exc:
                raise DecodeError() from exc
        chunks.append(content)
        cursor = end + len(b'endstream')
    outside.extend(data[cursor:])
    if b'/Encrypt' in outside:
        raise DecodeError()
    chunks.insert(0, bytes(outside))
    return chunks
