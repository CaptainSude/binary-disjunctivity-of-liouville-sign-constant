"""Generate the README's digit strip and verify the marked occurrences."""
from pathlib import Path


def bit(n):
    """Parity of the number of prime factors, counted with multiplicity."""
    result = 0
    d = 2
    while d * d <= n:
        while n % d == 0:
            result ^= 1
            n //= d
        d += 1
    return result ^ int(n > 1)


def strip():
    digits = ''.join(str(bit(n)) for n in range(1, 25))
    starts = [i for i in range(1, 25) if digits.startswith('1100', i-1)]
    assert starts == [7, 12, 19]
    yield '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 984 162" width="984" height="162" role="img" aria-labelledby="title desc">'
    yield '<title id="title">The first 24 binary digits of the Liouville-sign constant</title>'
    yield f'<desc id="desc">{digits}. The block 1100 starts at positions 7, 12 and 19.</desc>'
    yield '<rect width="984" height="162" rx="14" fill="#102D38"/>'
    yield '<g font-family="Arial, Helvetica, sans-serif" font-size="15" font-weight="bold">'
    yield '<text x="30" y="34" fill="#D4E8E8" letter-spacing="2">FIRST 24 DIGITS</text>'
    yield '<text x="952" y="34" text-anchor="end" fill="#84EDCD" letter-spacing="1.4">WORD  1100</text></g>'
    yield '<path d="M30 51H954" stroke="#395864"/>'
    yield '<g text-anchor="middle" font-family="ui-monospace, DejaVu Sans Mono, monospace">'
    for i in starts:
        yield f'<rect x="{27+(i-1)*39}" y="91" width="150" height="52" rx="8" fill="#81E7CB"/>'
    for i, digit in enumerate(digits, 1):
        hit = any(j <= i < j+4 for j in starts)
        x = 43.5 + (i-1)*39
        fg = "#0D3440" if hit else "#F2F8F8"
        yield f'<text x="{x}" y="79" fill="#B8CED5" font-size="16">{i}</text>'
        yield f'<text x="{x}" y="128" fill="{fg}" font-weight="bold" font-size="31">{digit}</text>'
    yield '</g></svg>'


if __name__ == '__main__':
    out = Path(__file__).resolve().parents[1] / 'docs' / 'digits.svg'
    out.write_text('\n'.join(strip()) + '\n', encoding='utf-8')
