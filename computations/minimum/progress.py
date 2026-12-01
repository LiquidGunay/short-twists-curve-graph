"""Check a genus-two seam ledger, or recover a shortcut directly from a signed word."""
import argparse
from collections import deque
import csv
from fractions import Fraction
from itertools import accumulate
from math import comb
from pathlib import Path

from atlas import edge_permutations
from verify_witnesses import census, chart_word, curves


def chart_counts(n, t):
    """Sum integer widths independently, including the disconnected chart."""
    counts = {j:0 for j in (1,2,4,5)}
    for middle in range((n-2*t)//2+1):
        for left in range(t, n-2*middle-t+1):
            right = n-2*middle-left
            # With h=min(a,left-a), b has max(0,right+1-2*max(0,t-2c-h)) choices.
            # Each h below left/2 occurs twice. Sum the linear and constant parts.
            top, pivot = left//2, t-2*middle
            low = max(0, pivot-right//2)
            high = min(top, pivot-1)
            terms = max(0, high-low+1)
            ramps = terms*(right+1-2*pivot+low+high)
            flat = max(0, top-max(0, pivot)+1)*(right+1)
            subtotal = 2*(ramps+flat)
            if left % 2 == 0:
                subtotal -= max(0, right+1-2*max(0, pivot-top))
            counts[2] += subtotal
            if middle == 0:
                counts[4] += subtotal
    if n >= 3*t:
        counts[5] = comb(n-3*t+2, 2)
        if n % 2 == 0:
            half = n//2
            # Chart 1 is two independent triples. Each entry is at most half-t.
            cap = half-t
            triples = sum((-1)**j*comb(3, j)*comb(half-j*(cap+1)+2, 2)
                          for j in range(4) if half-j*(cap+1) >= 0)
            counts[1] = triples**2
    return counts


def width_count(n, t=132):
    return sum(chart_counts(n,t).values())


def orbit_count(n, t, counts, separating_group):
    """Burnside count, independent of the C++ lexicographic orbit traversal."""
    middle_swaps, exchanged_pairs = 0, 0
    for c in range((n-2*t)//2+1):
        remaining = n-2*c
        if remaining % 2 == 0:
            # Both two-entry blocks are symmetric.
            lower_even = t+t%2
            middle_swaps += max(0,(remaining-t-lower_even)//2+1)
            # Interchanging the blocks can preserve or reverse their order.
            minimum = max(0,(t-2*c+1)//2)
            exchanged_pairs += max(0,remaining//2-2*minimum+1)
    total = counts[2]+middle_swaps+2*exchanged_pairs
    assert total%4 == 0
    result = total//4
    # The four active labels of chart 4 carry the dihedral group of order eight.
    ceil_half = (t+1)//2
    one_swap = sum(max(0,n-2*a-2*max(0,t-a)+1) for a in range(ceil_half,(n-t)//2+1))
    two_swaps = max(0,n//2-2*ceil_half+1) if n%2 == 0 else 0
    total = counts[4]+2*one_swap+3*two_swaps+2*int(n%4 == 0)
    assert total%8 == 0
    result += total//8
    if counts[5]:
        remainder = n-3*t
        result += sum((remainder-a)//2-a+1 for a in range(remainder//3+1))
    if counts[1]:
        half, cap = n//2, n//2-t
        fixed = {
            3:sum((-1)**j*comb(3,j)*comb(half-j*(cap+1)+2,2)
                  for j in range(4) if half-j*(cap+1) >= 0),
            1:sum(0 <= half-2*a <= cap for a in range(cap+1)),
            0:int(half%3 == 0 and half//3 <= cap)
        }
        terms = []
        for perm in separating_group:
            if perm[0] < 3:
                terms.append(fixed[sum(perm[j]==j for j in range(3))]
                             *fixed[sum(perm[j]==j for j in range(3,6))])
            else:
                terms.append(fixed[sum(perm[perm[j]]==j for j in range(3))])
        assert sum(terms)%len(terms) == 0
        result += sum(terms)//len(terms)
    return result


def displacement_table():
    """Ranges of the boundary prefix errors at every vertex of the width polytope."""
    charts = census.triangulations()
    quarter = Fraction(1,4)
    for chart in (2,4):
        mate, circles = charts[chart]
        reps = [p for p, q in enumerate(mate) if p < q]
        edge = {v:i for i,d in enumerate(reps) for v in (d,mate[d])}
        vertices = [(1,0,0),(0,1,0)] + ([(0,0,2*quarter)] if chart == 2 else [])
        for u,v,c in vertices:
            radius = 2*quarter+c
            values = []
            for alpha,beta in ((radius,0),(-radius,0),(0,radius),(0,-radius)):
                left, right = Fraction(u,2)-quarter, Fraction(v,2)-quarter
                a, b, e, f = left+alpha,left-alpha,right+beta,right-beta
                differences = (a,b,c,c,e,f) if chart == 2 else (a,0,b,e,0,f)
                spans = []
                for circle in circles:
                    prefix = list(accumulate((differences[edge[d]] for d in circle),initial=0))
                    assert prefix[-1] == 0
                    spans.append(max(prefix)-min(prefix))
                values.append(sum(spans)/2)
            assert max(values) == (5*quarter if c else 3*quarter)
            print(f"Chart {chart}, excess {(u,v,c)}: maximum centered discrepancy {max(values)}")


def verify_ledger(filename="seven-seams.csv", t=132, first=301):
    path = Path(__file__).with_name(filename)
    with path.open(encoding="ascii", newline="") as source:
        rows = [{k:int(v) for k, v in r.items()} for r in csv.DictReader(source)]
    assert rows and [r["crossings"] for r in rows] == list(range(first, rows[-1]["crossings"]+1))
    totals = dict.fromkeys(("widths","representatives","one","rays","disconnected","paths","survivors"),0)
    mate = census.triangulations()[1][0]
    group = edge_permutations(mate,[p for p,q in enumerate(mate) if p<q])
    for r in rows:
        n = r["crossings"]
        counts = chart_counts(n,t)
        assert r["widths"] == sum(counts.values()), (n, "raw widths")
        assert r["representatives"] == orbit_count(n,t,counts,group), (n, "width orbits")
        assert sum(r[k] for k in ("one","rays","disconnected","paths","survivors")) == n*r["representatives"]
        assert r["survivors"] == 0, (n, "needs an additional distance check")
        for k in totals:
            totals[k] += r[k]
    print(f"{filename}: complete seam rows {first}..{rows[-1]['crossings']}.")
    print("Representative shifts:", sum(r["crossings"]*r["representatives"] for r in rows))
    print("All labeled shifts:", sum(r["crossings"]*r["widths"] for r in rows))
    print(totals)
    return rows[-1]["crossings"]+1


def intrinsic_dual(word):
    """Dual graph of the complement of both curves, directly from signed crossings."""
    n = len(word)
    faces = curves.cut_faces(word)
    face_of = {d:f for f, boundary in enumerate(faces) for d in boundary}
    across_b = [[] for _ in faces]
    across_a = [[] for _ in faces]
    positive, negative = [0]*n, [0]*n
    for j, label in enumerate(word):
        p, q = 2*j, (2*j-1) % (2*n)
        if label < 0:
            p, q = q, p
        positive[abs(label)-1], negative[abs(label)-1] = p, q
        v, w = face_of[2*j], face_of[2*j+1]
        across_b[v].append(w)
        across_b[w].append(v)
    for j in range(n):
        v, w = face_of[positive[j]^1], face_of[negative[(j+1) % n]^1]
        across_a[v].append((w, 1))
        across_a[w].append((v, -1))
    return across_a, across_b, [f for f, boundary in enumerate(faces) if len(boundary) > 2]


def intrinsic_shortcut(word):
    """Find a closed dual walk with nonzero signed seam count and bounded costs."""
    across_a, across_b, anchors = intrinsic_dual(word)
    for a_cap, b_cap in ((3,39),(11,11),(39,3)):
        for start in anchors:
            queue = deque([(start,0,0,0)])
            best = {(start,0,0):0}
            while queue:
                v, k, winding, l = queue.popleft()
                if v == start and winding:
                    return k, l, winding
                if k < a_cap:
                    for w, sign in across_a[v]:
                        key = (w,k+1,winding+sign)
                        if l < best.get(key,b_cap+1):
                            best[key] = l
                            queue.appendleft((*key,l))
                if l < b_cap:
                    for w in across_b[v]:
                        key = (w,k,winding)
                        if l+1 < best.get(key,b_cap+1):
                            best[key] = l+1
                            queue.append((*key,l+1))
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--diagram", type=int, nargs=8, metavar=("CHART","W0","W1","W2","W3","W4","W5","SHIFT"),
                        help="recover a short dual walk in a specified connected gluing")
    args = parser.parse_args()
    if args.diagram:
        chart, *w, shift = args.diagram
        word = chart_word(*census.triangulations()[chart], w, shift)
        print("Seam crossings, other crossings, algebraic seam crossings:", intrinsic_shortcut(word))
    else:
        seven = verify_ledger()
        with Path(__file__).with_name("eight-seams.csv").open(encoding="ascii") as stream:
            first = int(next(csv.DictReader(stream))["crossings"])
        assert first%2 == 0 and first//2 <= seven
        verify_ledger("eight-seams.csv",first//2,first)
        displacement_table()


if __name__ == "__main__":
    main()
