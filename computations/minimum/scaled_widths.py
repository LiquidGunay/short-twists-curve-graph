"""Test every shift on the chart-2 ray h*(5,10,9,9,5,10), for 1 <= h <= 48."""
import argparse
import csv
from pathlib import Path
import subprocess

WIDTHS = (5, 10, 9, 9, 5, 10)
HEADER = ("scale", "crossings", "circuit", "one", "rays", "disconnected", "paths", "survivors")


def replay(checker):
    rows = []
    for h in range(1, 49):
        expected_widths = tuple(h * width for width in WIDTHS)
        crossings = 48 * h
        args = [str(checker), "widths-eight", "2", *map(str, expected_widths)]
        lines = subprocess.check_output(args, text=True).splitlines()
        shifts = []
        for line in lines[:-1]:
            prefix = f"SURVIVOR {crossings} chart 2 widths "
            assert line.startswith(prefix)
            widths, shift = line[len(prefix):].split(" shift ")
            assert tuple(map(int, widths.split())) == expected_widths
            shifts.append(int(shift))
        fields = lines[-1].split()
        assert fields[:2] == ["WIDTH", str(crossings)]
        assert tuple(fields[2::2]) == HEADER[2:]
        values = tuple(map(int, fields[3::2]))
        assert sum(values) == crossings and values[-1] == len(shifts)
        assert shifts == ([1295, 1297] if h == 48 else [])
        rows.append((h, crossings, *values))
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checker", type=Path, required=True, help="compiled seam_sieve.cpp")
    p.add_argument("--csv", type=Path, help="write counts for all 48 proportional systems")
    args = p.parse_args()
    rows = replay(args.checker.resolve())
    if args.csv:
        with args.csv.open("w", encoding="ascii", newline="") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(HEADER)
            writer.writerows(rows)
    print(f"Scales 1 through 47: all {sum(r[1] for r in rows[:-1]):,} shifts accounted for.")
    from twist_eight import ordered_key
    from upper_bounds import transposed
    from verify_witnesses import census, chart_word

    chart = census.triangulations()[2]
    widths = tuple(48 * width for width in WIDTHS)
    first, second = (chart_word(*chart, widths, s) for s in (1295, 1297))
    assert ordered_key(first) != ordered_key(second)
    assert ordered_key(first) == ordered_key(transposed(second))
    print("Scale 48: shifts 1295 and 1297 give the same unordered pair after exchanging endpoints.")

    from seven import elementary_path
    nearby = chart_word(*chart, (221, 439, 397, 397, 218, 440), 1217)
    path = elementary_path(nearby, 8)
    assert path and [count for _, count in path[0]] == [658, 235, 67, 16, 6, 2]
    print("A nearby 2112-crossing pair admits eight edges. Its exact distance remains undetermined.")


if __name__ == "__main__":
    main()
