"""Integer upper bounds and a strip-intersection calculation on the double torus."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from atlas import edge_permutations
from verify_witnesses import census, chart_word
from seven import SHIFT, WIDTHS


# Axis distances, (widths, shift) of each curve, flipped edges,
# side permutation of the second curve and its first twist exponent.
MIXED_CASES = [
    (5, 6, ((4,9,7,7,4,9),22), ((29,30,7,7,30,29),13),
     (0,), (4,3,2,1,0,5,6,7,8,9,10,11), -8),
    (6, 7, ((30,30,6,6,30,30),59), ((101,102,24,24,100,103),205),
     (2,3), (4,10,9,1,7,6,5,11,3,2,8,0), -10)
]


def crossing_key(word):
    """Forget basepoints, individual orientations and orientation of the surface."""
    n = len(word)
    choices = []
    for ordered in (word, word[::-1]):
        for direction in (1, -1):
            steps = [direction*(abs(ordered[(i+1) % n])-abs(x)) % n
                     for i, x in enumerate(ordered)]
            for sign in (1, -1):
                data = tuple(2*d + int(sign*x > 0) for d, x in zip(steps, ordered))
                smallest = min(data)
                choices.append(min(data[j:]+data[:j] for j, v in enumerate(data) if v == smallest))
    return min(choices)


def marked_systems(sample, mate, circles, symmetries):
    """Enumerate gluings of these permuted widths encoding the same ordered pair."""
    widths = sample["widths"]
    target = crossing_key(tuple(sample["word"]))
    for w in sorted({tuple(widths[j] for j in sym) for sym in symmetries}):
        for shift in range(sum(w)):
            try:
                word = chart_word(mate, circles, w, shift)
            except AssertionError:  # the gluing has multiple components
                continue
            if crossing_key(word) == target:
                yield w, shift


def strip_offsets(top, bottom, sx, sy):
    """Pairwise crossing offsets for straight strands from top to bottom."""
    p, q = top.count(0), top.count(1)
    n = p+q
    assert len(bottom) == n and bottom.count(0) == p
    def positions(row, color):
        return [j for j, entry in enumerate(row) if entry == color]
    xt, yt = positions(top, 0), positions(top, 1)
    xb, yb = positions(bottom, 0), positions(bottom, 1)
    def lifted(order, shift):
        return [order[(j+shift) % len(order)] + n*((j+shift)//len(order)) for j in range(len(order))]
    xl, yl = lifted(xb, sx), lifted(yb, sy)
    return Counter((xl[j]-yl[l])//n-(xt[j]-yt[l])//n for j in range(p) for l in range(q))


def strip_coefficients(mate, circles, x, y):
    ends = {}
    edge = 0
    for d, e in enumerate(mate):
        if d < e:
            ends[d] = (0,)*x[0][edge] + (1,)*y[0][edge]
            ends[e] = ends[d][::-1]
            edge += 1
    top, bottom = [tuple(color for d in boundary for color in ends[d]) for boundary in circles]
    return strip_offsets(top, bottom[::-1], x[1], y[1])


def mixed_upper():
    samples = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    mate, circles = census.triangulations()[2]
    symmetries = edge_permutations(mate, [d for d, e in enumerate(mate) if d < e])
    five = list(marked_systems(samples[0], mate, circles, symmetries))
    six = [s for sample in samples[1:] for s in marked_systems(sample, mate, circles, symmetries)]
    best = None
    for x in five:
        for y in six:
            coefficients = strip_coefficients(mate, circles, x, y)
            assert sum(coefficients.values()) == 40*132
            def crossings(k):
                return sum(mult*abs(a-k) for a, mult in coefficients.items())
            for k in range(-10, -4):
                values = (crossings(k), crossings(k+15))
                record = (max(values), x, y, k, values, sorted(coefficients.items()))
                if best is None or record < best:
                    best = record
    return best


def transposed(word):
    result = [0]*len(word)
    for i, v in enumerate(word, 1):
        result[abs(v)-1] = i if v > 0 else -i
    return tuple(result)


def flip_overlay(mate, circles, x, y, flipped, permutation):
    """Overlay two triangulations differing in disjoint quadrilateral diagonals."""
    reps = [d for d, e in enumerate(mate) if d < e]
    edge = {v:i for i, d in enumerate(reps) for v in (d, mate[d])}
    rotation = [3*(d//3)+(d+1)%3 for d in range(12)]
    new_rotation = rotation.copy()
    insert, removed, touched = {}, set(), set()
    for i in flipped:
        p, q = reps[i], mate[reps[i]]
        assert p//3 != q//3 and not {p//3, q//3} & touched
        touched.update((p//3, q//3))
        a, c = rotation[p], rotation[q]
        b, d = rotation[a], rotation[c]
        for tri in ((p,d,a),(q,b,c)):
            for j, v in enumerate(tri):
                new_rotation[v] = tri[(j+1)%3]
        insert[b], insert[d] = p, q
        removed.update((p, q))
    assert sorted(permutation) == list(range(12))
    assert all(permutation[rotation[d]] == new_rotation[permutation[d]]
               and permutation[mate[d]] == mate[permutation[d]] for d in range(12))
    inverse = {dst:src for src, dst in enumerate(permutation)}
    tags = {}
    for side, boundary in enumerate(circles):
        offset = 0
        for d in boundary:
            width = y[0][edge[d]]
            ranks = range(offset, offset+width)
            tags[d] = [sum(y[0])-1-j if side else j for j in ranks]
            offset += width
    rows, offsets = [], []
    for side, boundary in enumerate(circles):
        colors, ranks = [], []
        overlay = []
        for d in boundary:
            if d in insert:
                overlay.append((insert[d], False, True))
            overlay.append((d, True, d not in removed))
        for d, has_x, has_y in overlay:
            src = inverse[d]
            xs = [0]*x[0][edge[d]] if has_x else []
            ys = [1]*y[0][edge[src]] if has_y else []
            colors.extend(xs+ys if d < mate[d] else ys+xs)
            if has_y:
                assert src in circles[side]
                ranks.extend(tags[src])
        if side:
            colors.reverse()
            ranks.reverse()
        assert ranks == [(ranks[0]+j)%len(ranks) for j in range(sum(y[0]))]
        rows.append(colors)
        offsets.append(ranks[0])
    shift = (y[1]+offsets[0]-offsets[1]) % sum(y[0])
    outside = sum(x[0][i]*y[0][edge[inverse[reps[i]]]] for i in flipped)
    return outside, shift, strip_offsets(*rows, x[1], shift)


def marked_upper_bounds():
    mate, circles = census.triangulations()[2]
    samples = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    known = {d:set() for d in (5,6,7)}
    seven_seeds = [(WIDTHS, SHIFT), ((100,103,24,24,101,102),204)]
    for sample in samples+[dict(distance=7,word=chart_word(mate,circles,w,s)) for w,s in seven_seeds]:
        word = tuple(sample["word"])
        known[sample["distance"]].update((crossing_key(word),crossing_key(transposed(word))))
    bounds = {}
    for r, s, x, y, flipped, perm, k in MIXED_CASES:
        assert crossing_key(chart_word(mate,circles,*x)) in known[r]
        assert crossing_key(chart_word(mate,circles,*y)) in known[s]
        outside, shift, offsets = flip_overlay(mate,circles,x,y,flipped,perm)
        n = r+s-2
        powers = (k,k+2*n-3)
        counts = [outside+sum(freq*abs(a-t) for a,freq in offsets.items()) for t in powers]
        bounds[n] = max(counts)
        print(f"Distance {n}: exterior {outside}, adjusted shift {shift}, offsets {sorted(offsets.items())}, "
              f"powers {powers}, drawn intersections {counts}")
    return bounds


def upper_table(last, mixed):
    # Each fold is an actual pair at distance 2r-2. Doubling sends an
    # upper bound backwards to every lower distance, using integer division.
    bounds = {3:4, 4:12, 5:40, 6:132, 7:454, 8:2304, **mixed}
    for n in range(8, last+1):
        candidates = [bounds[n]] if n in bounds else []
        for r in range((n+3)//2, n):
            folded = 2*r-2
            power = min(2*r-4, 43)
            candidates.append(power*bounds[r]**2 // 2**(folded-n))
        for r in range(3,(n+3)//2):
            # Successive twists about the latest curve add r-2 to the
            # certified distance. Intermediate blocks use the full increment.
            seed = bounds[r]
            older, recent = seed, min(2*r-4,43)*seed**2
            distance = 2*r-2
            while distance < n:
                distance += r-2
                power = min(distance-1,44)
                if distance >= n:
                    candidates.append(min(n-1,44)*seed*recent+older)
                older, recent = recent, power*seed*recent+older
            candidates.append(recent//2**(distance-n))
        bounds[n] = min(candidates)
    return bounds


def lower_table(last, seven, eight):
    bounds = {3:4,4:12,5:40,6:132,7:seven,8:eight}
    for n in range(7,last+1):
        t, u = bounds[n-1], bounds[n-2]
        recurrence = (16*t+8*u+8)//9
        # At least one of these two slope estimates holds for each diagram.
        two_branches = min((12*t+8*u+6)//7, (24*t+10*u+12)//13)
        bounds[n] = max(bounds.get(n,0),2*t,recurrence,two_branches)
    return bounds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=12)
    args = parser.parse_args()
    best, x, y, k, values, frequencies = mixed_upper()
    print("Mixed construction:", x, y, "powers", (k, k+15), "crossings", values,
          "strip offsets", frequencies)
    mixed = marked_upper_bounds()
    assert mixed[9] <= best
    released = []
    for filename in ("seven-seams.csv","eight-seams.csv"):
        with Path(__file__).with_name(filename).open(encoding="ascii") as stream:
            rows = list(csv.DictReader(stream))
        released.append(int(rows[-1]["crossings"])+1)
    lower = lower_table(args.through,*released)
    print("Distance, lower bound, upper bound")
    for n, value in sorted(upper_table(args.through, mixed).items()):
        if n <= args.through:
            print(n, lower[n], value)


if __name__ == "__main__":
    main()
