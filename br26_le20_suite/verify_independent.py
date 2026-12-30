"""Replay both satisfiable controls and the 14 rectangle profiles."""
from itertools import combinations
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def profiles():
    for e in range(59, 62):
        q = e - 53
        yield "res3", (0, q, 17 - q, 1)
        for f in range((e - 54) // 2 + 1):
            q = e - 54 - 2 * f
            yield "desc", (f, q, 18 - f - q, 0)


def check(exe, mode, profile, threshold):
    args = [exe, "18", "13", str(threshold), mode, *map(str, profile)]
    lines = subprocess.check_output(args, text=True).splitlines()
    expected = "SAT" if threshold == 7 else "UNSAT"
    status, nodes, *details = lines[0].split()
    suffix = f"m=18 n=13 u={threshold} mode={mode} prof=" + str(profile).replace(" ", "")
    if (status != expected or not nodes.startswith("nodes=") or int(nodes[6:]) <= 0
            or " ".join(details) != suffix or len(lines) != (19 if threshold == 7 else 1)):
        raise ValueError(lines)
    if threshold == 7:
        if any(len(s) != 13 or set(s) - set("01") for s in lines[1:]):
            raise ValueError("Malformed control")
        rows = [int(s, 2) for s in lines[1:]]
        if tuple(sum(x.bit_count() == d for x in rows) for d in (5, 4, 3, 2)) != profile:
            raise ValueError("Wrong degree profile")
        if any((x & y).bit_count() > 1 for x, y in combinations(rows, 2)):
            raise ValueError("Red rectangle")
        if any((x | y | z | w).bit_count() < 7 for x, y, z, w in combinations(rows, 4)):
            raise ValueError("Blue rectangle")
    print(lines[0], flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as temporary:
        exe = Path(temporary) / "indep_verify"
        source = Path(__file__).with_name("indep_verify.cpp")
        subprocess.run([os.environ.get("CXX", "clang++"), "-std=c++20", "-O3",
                        "-march=native", source, "-o", exe], check=True)
        cases = list(profiles())
        if len(set(cases)) != 14:
            raise ValueError("Incomplete profile list")
        for mode, profile in cases[:2]:
            check(exe, mode, profile, 7)
        for mode, profile in cases:
            check(exe, mode, profile, 8)
        print("PASS: two satisfiable controls and 14 UNSAT profiles")
