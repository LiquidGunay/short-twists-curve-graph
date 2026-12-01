"""Count the rooted positive band systems by deleting one paired dart at a time."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod


@lru_cache(None)
def pairings(degrees, faces):
    """Pairings of fixed, labeled, cyclic vertex lists with exactly this many faces."""
    if faces < 0:
        return 0
    if not degrees:
        return int(faces == 0)
    first, rest = degrees[0], degrees[1:]
    if first == 0:
        return pairings(rest, faces - 1)
    if not faces or sum(degrees) % 2:
        return 0
    # The first dart pairs in its own list, splitting the vertex, or at a
    # different vertex, merging the two lists. Both preserve face boundaries.
    result = sum(pairings(tuple(sorted((*rest, j, first-2-j))), faces)
                 for j in range(first-1))
    for i, other in enumerate(rest):
        merged = (*rest[:i], *rest[i+1:], first+other-2)
        result += other * pairings(tuple(sorted(merged)), faces)
    return result


def connected_two(degrees):
    result = pairings(degrees, 2)
    # A disconnected map with two faces has exactly two one-faced components.
    # Give the component containing the first vertex a distinguished role.
    for k in range(1, len(degrees)):
        for tail in combinations(range(1, len(degrees)), k-1):
            left = {0, *tail}
            a = tuple(d for i, d in enumerate(degrees) if i in left)
            b = tuple(d for i, d in enumerate(degrees) if i not in left)
            result -= pairings(a, 1)*pairings(b, 1)
    return result


def profiles(length, total, minimum=3):
    if length == 0:
        if total == 0:
            yield ()
        return
    for degree in range(minimum, total//length+1):
        for tail in profiles(length-1, total-degree, degree):
            yield (degree, *tail)


def count_by_vertices(genus):
    rank = 2*genus-1
    answer = {}
    for vertices in range(1, 2*rank-1):
        darts = 2*(rank+vertices-1)
        total = 0
        for degrees in profiles(vertices, darts):
            relabelings = prod(d**m * factorial(m) for d, m in Counter(degrees).items())
            numerator = darts * connected_two(degrees)
            assert numerator % relabelings == 0
            total += numerator // relabelings
        answer[vertices] = total
    return answer


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("genus", type=int, choices=(2, 3))
    args = p.parse_args()
    counts = count_by_vertices(args.genus)
    print("Rooted connected two-boundary maps by number of vertices:", counts)
    print("Total rooted maps:", sum(counts.values()))
