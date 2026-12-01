"""Trace the four mixed upper-bound diagrams and verify their complementary disks."""
import argparse
from array import array
from collections import Counter

from upper_bounds import MIXED_CASES, census, flip_overlay


def crossing_orders(chart, x, y, flips, permutation, power):
    mate, circles = chart
    outside, y_shift, offsets = flip_overlay(mate, circles, x, y, flips, permutation)
    representatives = [p for p, q in enumerate(mate) if p < q]
    edge = {p:i for i, d in enumerate(representatives) for p in (d,mate[d])}
    widths = [[x[0][edge[d]] for d in range(12)],
              [y[0][edge[permutation.index(d)]] for d in range(12)]]
    diagonals = [p for i in flips for p in (representatives[i],mate[representatives[i]])]
    insert = {3*(p//3)+(p+2)%3:p for p in diagonals}

    def bundle(color, side):
        return [(color,side,j) for j in range(widths[color][side])]

    rows = []
    for side, circle in enumerate(circles):
        row = []
        for d in circle:
            if d in insert:
                row.extend(bundle(1,insert[d]))
            old = bundle(0,d)
            new = [] if d in diagonals else bundle(1,d)
            row.extend(old+new if d < mate[d] else new+old)
        rows.append(row[::-1] if side else row)
    top, bottom = [[[(j,v) for j,v in enumerate(row) if v[0]==color]
                    for color in (0,1)] for row in rows]
    circumference = len(rows[0])
    collar, exterior = {}, {}
    for color, shift in enumerate((x[1], y_shift)):
        for j, (_,end) in enumerate(top[color]):
            other = bottom[color][(j+shift)%len(bottom[color])][1]
            sequence = []
            collar[end] = other, 1, sequence
            collar[other] = end, -1, sequence
        for d in representatives:
            for j in range(widths[color][d]):
                end = color,d,j
                other = color,mate[d],widths[color][d]-1-j
                sequence = []
                exterior[end] = other, 1, sequence
                exterior[other] = end, -1, sequence

    def lifted_segments(color, shift):
        row = bottom[color]
        for j, (position,end) in enumerate(top[color]):
            periods, rank = divmod(j+shift,len(row))
            yield position, row[rank][0]+circumference*periods, collar[end][2]

    # A translate intersects at height (multiple - initial difference) / change.
    negative = bytearray()
    for tx,bx,x_events in lifted_segments(0,x[1]):
        for ty,by,y_events in lifted_segments(1,y_shift+power*len(bottom[1])):
            start, stop = tx-ty,bx-by
            for j in range(min(start,stop)//circumference+1, max(start,stop)//circumference+1):
                numerator,denominator = abs(j*circumference-start), abs(stop-start)
                assert 0 < numerator < denominator
                event = len(negative)
                negative.append(stop>start)
                crossing = numerator/denominator,numerator,denominator,event
                x_events.append(crossing)
                y_events.append(crossing)
    for _,direction,sequence in collar.values():
        if direction == 1:
            # The floating key only proposes an order. Confirm it by exact cross products.
            sequence.sort()
            assert all(a[1]*b[2]<b[1]*a[2] for a,b in zip(sequence,sequence[1:]))
            sequence[:] = [crossing[3] for crossing in sequence]
    for i in flips:
        d = representatives[i]
        for ix in range(widths[0][d]):
            for iy in range(widths[1][d]):
                event = len(negative)
                negative.append(1)
                exterior[0,d,ix][2].append(event)
                exterior[1,d,iy][2].append(event)
            # The old strand meets new strands in decreasing boundary-index order.
            exterior[0,d,ix][2].reverse()
    count = len(negative)
    assert count == outside+sum(freq*abs(h-power) for h,freq in offsets.items())

    orders = []
    for color in (0,1):
        end = origin = top[color][0][1]
        order = array('i')
        for _ in range(len(top[color])):
            for arcs in (collar,exterior):
                end,direction,sequence = arcs[end]
                if direction == 1:
                    order.extend(sequence)
                else:
                    for event in reversed(sequence):
                        order.append(event)
                        negative[event] ^= 1
            if end == origin:
                break
        assert end==origin and len(order)==count
        orders.append(order)
    return orders, negative


def face_profile(orders, negative):
    # Local halfedges are x+, y+, x-, y-. A crossing sign chooses the cyclic rotation.
    opposite = array('i',[0])*(4*len(negative))
    for color,order in enumerate(orders):
        prev = order[-1]
        for v in order:
            p, q = 4*prev+color, 4*v+color+2
            opposite[p],opposite[q] = q,p
            prev = v
    seen = bytearray(len(opposite))
    faces = Counter()
    for start in range(len(opposite)):
        if seen[start]:
            continue
        port, length = start,0
        while not seen[port]:
            seen[port] = 1
            v,local = divmod(opposite[port],4)
            port = 4*v+(local+(-1 if negative[v] else 1))%4
            length += 1
        assert port==start
        faces[length] += 1
    return faces


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=int, choices=(9,11))
    args = parser.parse_args()
    chart = census.triangulations()[2]
    for r,s,x,y,flips,perm,k in MIXED_CASES:
        target = r+s-2
        if args.target and args.target != target:
            continue
        for power in (k,k+2*target-3):
            orders, negative = crossing_orders(chart,x,y,flips,perm,power)
            faces = face_profile(orders,negative)
            assert faces=={4:len(negative)-6, 6:4}
            print(f"Distance target {target}, twist {power}, crossings {len(negative)}, faces {dict(faces)}")


if __name__ == "__main__":
    main()
