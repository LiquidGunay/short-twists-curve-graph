"""Construct the small test circle used in the quantitative doubling proof."""
import argparse
from fractions import Fraction as F
from math import floor

from verify_witnesses import census


def square_shortcut(charts, threshold, chart, widths, shift):
    if chart not in (2,4):
        raise ValueError("expected chart 2 or 4")
    n = sum(widths)
    excess = n-2*threshold
    if min(widths) < 0 or not 0 <= excess < threshold:
        raise ValueError("expected nonnegative widths with twice the threshold <= N < three times the threshold")
    if chart == 2:
        a, aa, c, cc, b, bb = widths
        assert c == cc
        main = (0,1,4,5)
    else:
        a, c, aa, b, cc, bb = widths
        assert c == cc == 0
        main = (0,2,3,5)
    assert min(a+aa,b+bb,min(a,aa)+min(b,bb)+2*c) >= threshold
    mate, circles = charts[chart]
    edges = [d for d, e in enumerate(mate) if d < e]
    band = {v:i for i,d in enumerate(edges) for v in (d,mate[d])}
    k = F(n,4)
    partitions, centers, spans = [], [], []
    for sides in (circles[0], circles[1][::-1]):
        actual, reference = 0, F(0)
        errors, blocks = [F(0)], []
        for d in sides:
            e = band[d]
            if e in main:
                blocks.append((e,actual,widths[e]))
                reference += k
            actual += widths[e]
            errors.append(actual-reference)
        assert actual == reference == n and len(blocks) == 4
        partitions.append(blocks)
        centers.append((max(errors)+min(errors))/2)
        spans.append(max(errors)-min(errors))
    top, bottom = partitions
    assert [cell[0] for cell in bottom] == [top[-j % 4][0] for j in range(4)]
    error = sum(spans)/2+1
    assert error <= 5*F(excess,4)+1
    reference_shift = shift-centers[1]+centers[0]
    j = floor((reference_shift+k)/(2*k))
    delta = reference_shift-2*j*k
    sign, h = (1 if delta >= 0 else -1), abs(delta)
    if h <= k/2+error:
        p, q, degree = 2*j, 1, 1
    elif h >= 3*k/4:
        p, q, degree = 2*j+sign, 1, 2
    else:
        p, q, degree = 6*j+2*sign, 3, 1

    def gap(blocks, position):
        wraps = floor(position/4)
        point = position-4*wraps
        _, start, width = blocks[floor(point)]
        value = start+width*(point-floor(point))
        return wraps*n+floor(value+F(1,2))

    epsilon = F(1,q*(8*n+1))
    for sheet in range(4):
        start = sheet+epsilon
        top_point = start
        gaps = []
        for _ in range(q*degree):
            lower = top_point+F(p,q)
            gaps.append((gap(top,top_point),gap(bottom,lower)))
            top_point = (-floor(lower)) % 4 + (lower-floor(lower))
            if top_point == start:
                break
        if top_point != start or len(gaps) != degree*q:
            continue
        crossings = sum(abs(b-a-shift) for a,b in gaps)
        assert crossings <= k/2+2*error <= F(n,8)+5*F(excess,2)+2
        return (p,q), degree, gaps, crossings
    raise RuntimeError("the predicted short lifted slope was missing")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("threshold",type=int)
    parser.add_argument("chart",type=int)
    parser.add_argument("widths",nargs=6,type=int)
    parser.add_argument("shift",type=int)
    a = parser.parse_args()
    slope, degree, gaps, count = square_shortcut(census.triangulations(),a.threshold,a.chart,a.widths,a.shift)
    print("Torus slope",slope,"cover degree",degree,"lifted gaps",gaps)
    print("Intersections with seam and second curve at most",len(gaps),count)
