"""Reconstruct a marked distance-seven example and audit the near-doubling chart inequalities.

With --checker and --atlas also run the full six-step shortcut test, independent
of the intersection minima. The chart and examples use zero-based numbering.
"""
import argparse
from collections import Counter
import csv
from pathlib import Path
import subprocess

from verify_witnesses import census, chart_word, curves


WIDTHS = (100, 102, 25, 25, 100, 102)
SHIFT = 205


def masks_in_chart(mate, first_circle):
    representatives = [d for d, e in enumerate(mate) if d < e]
    band = {dart: i for i, d in enumerate(representatives) for dart in (d, mate[d])}
    balance = tuple(sum(band[d] == i for d in first_circle)-1 for i in range(6))
    masks = {frozenset(band[d] for d, _, _ in route) for route in curves.normal_curves(mate, 1)}
    if all(c >= 0 for c in balance) or all(c <= 0 for c in balance):
        forced_zero = {i for i, c in enumerate(balance) if c}
        masks = {m - forced_zero for m in masks}
    minimal = {m for m in masks if not any(other < m for other in masks)}
    return balance, {tuple(sorted(m)) for m in minimal}


def verify_charts(charts):
    # Inclusion-minimal masks after using width nonnegativity and balance.
    expected = [
        ((0,1,1,1,1,1), {()}),
        ((1,1,1,-1,-1,-1), {(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)}),
        ((0,0,1,-1,0,0), {(0,1),(4,5)} |
         {(a,2,3,b) for a in (0,1) for b in (4,5)}),
        ((1,1,1,1,0,0), {()}),
        ((0,-1,0,0,-1,0), {(0,2),(0,3),(0,5),(2,3),(2,5),(3,5)}),
        ((1,0,0,1,1,0), {(1,),(2,),(5,)})
    ]
    for i, (mate, circles) in enumerate(charts):
        result = masks_in_chart(mate, circles[0])
        assert result == expected[i], (i, result)
        print(f"Chart {i}: balance {result[0]}, minimal masks {sorted(result[1])}", flush=True)


def count_widths(n, t):
    # At c=0 both charts occur. For a fixed a count the entire admissible
    # interval of b at once, independently of the C++ gluing loop.
    total = 0
    for c in range((n-2*t)//2+1):
        for left in range(t, n-2*c-t+1):
            right = n-2*c-left
            for a in range(left+1):
                b_min = max(0, t-2*c-min(a, left-a))
                total += (2 if c == 0 else 1)*max(0, right-2*b_min+1)
    return total


def verify_ledger():
    sums = Counter()
    with Path(__file__).with_name("seven-census.csv").open(encoding="ascii", newline="") as source:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(source)]
    assert [r["crossings"] for r in rows] == list(range(264,301))
    for row in rows:
        n = row["crossings"]
        assert row["distance"] == 7 and row["complete"] == 1
        assert row["widths"] == count_widths(n, 132)
        assert row["shifts"] == n*row["widths"] and row["connected"] == row["rejected"]
        assert row["survivors"] == 0
        sums.update({k: row[k] for k in ("widths", "shifts", "connected")})
    print("Census 264..300:", dict(sums), flush=True)


def elementary_path(word, budget):
    """Find a positive path using only elementary moves and the final ribbon test."""
    profile = curves.ribbon_face_lengths(word) if word else []
    if not word or len(profile) > len(word)-2:
        return [], (len(word), len(profile))
    if budget == 2:
        return None
    mate, strips = curves.triangulate(curves.cut_faces(word))
    edges = [d for d, other in enumerate(mate) if d < other]
    candidates = []
    for route in curves.normal_curves(mate, 1):
        hits = {min(d, mate[d]) for d, _, _ in route}
        weights = tuple(int(edge in hits) for edge in edges)
        child = curves.neighbour_pair(route, strips)
        candidates.append((len(child), weights, child))
    for n, weights, child in sorted(candidates):
        path = elementary_path(child, budget-1)
        if path is not None:
            rest, terminal = path
            return [(weights,n)]+rest, terminal
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="compiled discovery.cpp")
    parser.add_argument("--atlas", type=Path, help="text file written by atlas.py")
    parser.add_argument("--word", action="store_true", help="also print the signed permutation")
    args = parser.parse_args()
    if bool(args.checker) != bool(args.atlas):
        parser.error("provide both --checker and --atlas for the full shortcut audit")
    charts = census.triangulations()
    verify_charts(charts)
    verify_ledger()
    mate, circles = charts[2]
    word = chart_word(mate, circles, WIDTHS, SHIFT)
    profile = Counter(curves.ribbon_face_lengths(word))
    assert profile == {4:len(word)-6, 6:4}
    print("Example:", WIDTHS, "shift", SHIFT, "intersections", len(word), "faces", dict(profile), flush=True)
    path = elementary_path(word, 7)
    assert path is not None and len(path[0]) == 5
    print("Positive path (weights, new crossing count):", path[0], "terminal (N,f):", path[1], flush=True)
    if args.word:
        print(*word, flush=True)
    if args.checker:
        result = subprocess.run([str(args.checker.resolve()), str(args.atlas.resolve()), "audit", "6"],
                                input=" ".join(map(str, word)), text=True, capture_output=True, check=True)
        print(result.stdout, end="")
        if "within 6 0" not in result.stdout.splitlines():
            raise RuntimeError("failed to exclude a six-edge path")
        print("The displayed seven-edge path and the six-edge exclusion give exact distance seven.")


if __name__ == "__main__":
    main()
