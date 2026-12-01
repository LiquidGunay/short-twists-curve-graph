"""Classify the complete two extremal census rows up to homeomorphism."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess

from upper_bounds import crossing_key, transposed
from verify_witnesses import census, chart_word


BOUNDARIES = {
    5: (40, [
        ((2,11,7,7,2,11),4), ((4,9,7,7,4,9),22),
        ((9,4,7,7,9,4),5), ((11,2,7,7,11,2),23)
    ], 179510),
    6: (132, [
        ((29,30,7,7,30,29),13), ((29,30,7,7,30,29),59),
        ((30,29,7,7,29,30),14), ((30,29,7,7,29,30),60),
        ((30,30,6,6,30,30),13), ((30,30,6,6,30,30),59)
    ], 49167076)
}


def unordered(word):
    return min(crossing_key(word), crossing_key(transposed(word)))


def verify(checker=None):
    mate, circles = census.triangulations()[2]
    samples = json.loads(Path(__file__).with_name("witnesses.json").read_text(encoding="utf-8"))
    for d, (n, gluings, count) in BOUNDARIES.items():
        if checker:
            output = subprocess.check_output([str(checker.resolve()),str(d),str(n),str(n),"all"],text=True)
            actual = []
            for line in output.splitlines()[:-1]:
                match = re.fullmatch(r"SURVIVOR (\d+) (\d+) chart (\d+) widths ((?:\d+ ){6})shift (\d+) word (.*)",line)
                assert match and tuple(map(int, match.group(1,2,3))) == (d,n,2)
                w, s = tuple(map(int,match[4].split())), int(match[5])
                assert chart_word(mate,circles,w,s) == tuple(map(int,match[6].split()))
                actual.append((w,s))
            fields = output.splitlines()[-1].split()
            assert fields[:3] == ["ROW",str(d),str(n)]
            row = dict(zip(fields[3::2],map(int,fields[4::2])))
            assert row["complete"] == 1 and row["connected"] == count
            assert row["rejected"] == count-len(gluings) and row["survivors"] == len(gluings)
            assert sorted(actual) == sorted(gluings)
        words = [chart_word(mate,circles,w,s) for w, s in gluings]
        ordered = Counter(crossing_key(word) for word in words)
        classes = Counter(unordered(word) for word in words)
        assert set(classes) == {unordered(tuple(s["word"])) for s in samples if s["distance"] == d}
        print(f"Distance {d}, {n} crossings: {len(gluings)} gluings, "
              f"{len(ordered)} ordered and {len(classes)} unordered homeomorphism classes.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checker", type=Path, help="rerun the complete rows with certify_lower")
    verify(parser.parse_args().checker)
