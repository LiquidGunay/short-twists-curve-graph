"""Bound crossings of three lifted torus slopes by averaging over their sheets."""
import argparse
from fractions import Fraction
from math import floor

from verify_witnesses import census


SLOPES = ((0, 1, 1), (2, 1, 1), (1, 1, 2), (3, 1, 2),
          (2, 3, 1), (4, 3, 1), (8, 3, 1), (10, 3, 1))


def boundary_blocks(charts, chart, widths):
    """Prefix coordinate and width for each of the four through bands."""
    mate, circles = charts[chart]
    representatives = [p for p, other in enumerate(mate) if p < other]
    band = {d: i for i, p in enumerate(representatives) for d in (p, mate[p])}
    main = {0, 1, 4, 5} if chart == 2 else {0, 2, 3, 5}
    result = []
    for circle in (circles[0], reversed(circles[1])):
        prefix, blocks = 0, []
        for dart in circle:
            edge = band[dart]
            if edge in main:
                blocks.append((prefix, widths[edge]))
            prefix += widths[edge]
        assert len(blocks) == 4 and prefix == sum(widths)
        result.append(blocks)
    return result


def coordinate(blocks, x, circumference):
    index = floor(x)
    start, width = blocks[index % 4]
    return (index // 4) * circumference + start + width * (x - index)


def center_difference(top, bottom):
    # Mean bottom coordinate minus mean top coordinate, integrated over four sheets.
    def eight_times_mean(blocks):
        return sum(2 * start + width for start, width in blocks)
    return Fraction(eight_times_mean(bottom) - eight_times_mean(top), 8)


def lifts(p, q, degree):
    for sheet in range(4):
        start = sheet + Fraction(1, 2*q)
        x, segments = start, []
        for _ in range(q * degree):
            y = x + Fraction(p, q)
            segments.append((x, y))
            x = (-floor(y)) % 4 + (y - floor(y))
        if x == start:
            yield segments


def vertex_widths(chart):
    """Width differences from four reference bands, at excess one."""
    half, quarter = Fraction(1, 2), Fraction(1, 4)
    vertices = [(1, 0, 0), (0, 1, 0)]
    if chart == 2:
        vertices.append((0, 0, half))
    for u, v, c in vertices:
        radius = half + c
        for alpha, beta in ((radius, 0), (-radius, 0), (0, radius), (0, -radius)):
            left, right = u * half - quarter, v * half - quarter
            a, aa, b, bb = left + alpha, left - alpha, right + beta, right - beta
            yield (a, aa, c, c, b, bb) if chart == 2 else (a, 0, aa, b, 0, bb)


def normalized_error(charts, chart, widths, p, q, degree):
    assert sum(widths) == 0
    top, bottom = boundary_blocks(charts, chart, widths)
    center = center_difference(top, bottom)
    errors = [abs(coordinate(bottom, y, 0) - coordinate(top, x, 0) - center)
              for segments in lifts(p, q, degree) for x, y in segments]
    assert errors
    return sum(errors) / len(errors)


def verify_table(charts):
    half, quarter = Fraction(1, 2), Fraction(1, 4)
    third, five_twelfths = Fraction(1, 3), Fraction(5, 12)
    expected = {2: (half, half, quarter, half, five_twelfths, five_twelfths, half, half),
                4: (half, half, quarter, quarter, third, third, third, third)}
    for chart in (2, 4):
        maxima = tuple(max(normalized_error(charts, chart, w, *slope)
                           for w in vertex_widths(chart)) for slope in SLOPES)
        assert maxima == expected[chart]
        print(f"Chart {chart} maximum average errors:", ", ".join(map(str, maxima)))


def best_offset(ends, shift):
    # Between consecutive fractional endpoints the integer diagram is constant.
    breaks = sorted({Fraction(0), Fraction(1)} | {x - floor(x) for pair in ends for x in pair})
    choices = []
    for lo, hi in zip(breaks, breaks[1:]):
        offset = (lo + hi) / 2
        gaps = tuple((floor(a + offset), floor(b + offset)) for a, b in ends)
        cost = sum(abs(b - a - shift) for a, b in gaps)
        choices.append((cost, offset, gaps))
    return min(choices)


def shortcut(charts, t, chart, widths, shift):
    n = sum(widths)
    excess = n - 2*t
    if chart not in (2, 4) or len(widths) != 6 or min(widths) < 0 or not 0 <= excess < t:
        raise ValueError("give nonnegative near-doubling widths in chart 2 or 4")
    if chart == 2:
        a, aa, c, cc, b, bb = widths
        assert c == cc
    else:
        a, c, aa, b, cc, bb = widths
        assert c == cc == 0
    assert min(a + aa, b + bb, min(a, aa) + min(b, bb) + 2*c) >= t
    top, bottom = boundary_blocks(charts, chart, widths)
    k = Fraction(n, 4)
    ref_shift = shift - center_difference(top, bottom)
    j = floor((ref_shift + k) / (2*k))
    sign = 1 if ref_shift >= 2*j*k else -1
    choices = []
    for p, q, degree in ((2*j, 1, 1), (6*j + 2*sign, 3, 1), (2*j + sign, 1, 2)):
        for segments in lifts(p, q, degree):
            ends = [(coordinate(top, x, n), coordinate(bottom, y, n)) for x, y in segments]
            cost, offset, gaps = best_offset(ends, shift)
            choices.append((cost, p, q, degree, offset, gaps))
    best = min(choices)
    h = abs(ref_shift - 2*j*k)
    error = Fraction(excess, 2)
    branch = (k + 3*error)/2 if 3*h <= 2*k else (2*k + 12*error)/5
    assert best[0] <= min(k/2 + 2*error, branch)
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--diagram", nargs=9, type=int, metavar="INTEGER",
                        help="threshold, chart, six widths and shift")
    args = parser.parse_args()
    charts = census.triangulations()
    verify_table(charts)
    if args.diagram:
        t, chart, *widths, shift = args.diagram
        cost, p, q, degree, offset, gaps = shortcut(charts, t, chart, widths, shift)
        print(f"Slope ({p},{q}), degree {degree}, rounding offset {offset}, lifted gaps {gaps}.")
        print(f"Crossings with the two endpoints at most {len(gaps)} and {cost}.")


if __name__ == "__main__":
    main()
