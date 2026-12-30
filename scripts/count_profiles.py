"""Count distinct unordered degree profiles in the archived flow relaxation."""
import json
from pathlib import Path

data = Path(__file__).resolve().parents[1] / "data"
for n, low, high in [(19, 76, 88), (36, 216, 223)]:
    raw = json.loads((data / f"class{n}.json").read_text())
    pairs = set()
    histogram = {}
    for key, entries in sorted(raw.items(), key=lambda kv: int(kv[0])):
        e = int(key)
        if not low <= e <= high:
            continue
        before = len(pairs)
        for rows, cols, flow in entries:
            if len(flow) != len(rows) or any(len(row) != len(cols) for row in flow):
                raise ValueError("Wrong flow dimensions")
            if any(type(v) is not int or v < 0 for row in flow for v in row):
                raise ValueError("Bad flow value")
            pair = []
            for side, values in ((rows, flow), (cols, zip(*flow))):
                degrees = tuple(sorted((d, count) for d, count in side))
                if (len(dict(degrees)) != len(side) or sum(c for _, c in side) != n
                        or sum(d*c for d, c in side) != e
                        or [sum(v) for v in values] != [d*c for d, c in side]):
                    raise ValueError("Bad degree or incidence total")
                pair.append(degrees)
            pairs.add(tuple(sorted(pair)))
        histogram[e] = len(pairs) - before
        if histogram[e] != len(entries):
            raise ValueError("Repeated unordered pair")
    print(f"N={n} edges={low}..{high} pairs={len(pairs)} counts={histogram}")
