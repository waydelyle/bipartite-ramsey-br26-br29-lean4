#!/usr/bin/env python3
"""
Portable deterministic Lean 4 certificate generator for BR(2, 9) <= 37.
Reads a compact certificate JSON file (--input), extracts the dependency cone
for {(36, 32, 8, 9), (36, 31, 8, 9)}, generates exact FlowDual EProof steps
(avgRow, avgCol, rangeEmpty, hullRow, hullCol, dpRow, dpCol, farkas), packs cap
and lower-bound tables into base-4096 / base-16384 hex Nat literals, prints
the input JSON SHA-256, and emits into
--output-dir:
  - BR29Tables.lean
  - BR29Check2.lean .. BR29Check9.lean (8 independent modules)
  - BR29Cert.lean
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
import hashlib
import json
from pathlib import Path


def flip(u: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    m, n, a, b = u
    return n, m, b, a


def square(k: int, e: int) -> int:
    q, r = divmod(e, k)
    return k * q * q + r * (2 * q + 1)


def choose2(d: int) -> int:
    return d * (d - 1) // 2


@cache
def cap(m: int, n: int) -> int:
    if m * n == 0:
        return 0
    upper = m * n
    if m > 1:
        upper = min(upper, m * cap(m - 1, n) // (m - 1))
    if n > 1:
        upper = min(upper, n * cap(m, n - 1) // (n - 1))
    while square(m, upper) - upper > n * (n - 1) or square(n, upper) - upper > m * (m - 1):
        upper -= 1
    return upper


def get_lb(table: dict[tuple[int, int, int, int], int], m: int, n: int, a: int, b: int) -> int:
    if m < a or n < b:
        return 0
    if a == 1:
        return m * (n + 1 - b)
    if b == 1:
        return n * (m + 1 - a)
    return table.get((m, n, a, b), 0)


def opt_for_deg(
    table: dict[tuple[int, int, int, int], int],
    m: int,
    n: int,
    a: int,
    b: int,
    e: int,
    opp_min: int,
    lb_rem: int,
    cap_rem: int,
    d: int,
) -> tuple[int, int, int, int] | None:
    if d <= n and d <= e:
        rem = e - d
        if lb_rem <= rem <= cap_rem:
            x_lo = max(d, d * opp_min)
            x_hi = 0 if d == 0 else min(e, d + m - 1)
            if x_lo <= x_hi and x_lo <= e:
                lb_res = get_lb(table, m - 1, n - d, a - 1, b)
                cap_res = cap(m - 1, n - d)
                lo_res = max(lb_res, e - x_hi)
                hi_res = min(cap_res, e - x_lo)
                if lo_res <= hi_res:
                    min_x = max(d, e - hi_res)
                    max_x = min(0 if d == 0 else d + m - 1, e - lo_res)
                    return (d, min_x, max_x, lo_res)
    return None


def stabilize(
    table: dict[tuple[int, int, int, int], int],
    m: int,
    n: int,
    a: int,
    b: int,
    e: int,
) -> tuple[int, int] | None:
    lb_rem_r, cap_rem_r = get_lb(table, m - 1, n, a, b), cap(m - 1, n)
    lb_rem_c, cap_rem_c = get_lb(table, n - 1, m, b, a), cap(n - 1, m)
    r_min = max(0, e - cap_rem_r)
    c_min = max(0, e - cap_rem_c)
    for _ in range(m + n):
        if e < r_min * m or e < c_min * n:
            return None
        r_hi = min(n, max(0, e - lb_rem_r))
        c_hi = min(m, max(0, e - lb_rem_c))
        nr = next(
            (
                d
                for d in range(r_min, r_hi + 1)
                if opt_for_deg(table, m, n, a, b, e, c_min, lb_rem_r, cap_rem_r, d) is not None
            ),
            None,
        )
        nc = next(
            (
                d
                for d in range(c_min, c_hi + 1)
                if opt_for_deg(table, n, m, b, a, e, r_min, lb_rem_c, cap_rem_c, d) is not None
            ),
            None,
        )
        if nr is None or nc is None:
            return None
        if nr <= r_min and nc <= c_min:
            return (r_min, c_min)
        r_min, c_min = max(r_min, nr), max(c_min, nc)
    if e < r_min * m or e < c_min * n:
        return None
    return (r_min, c_min)


def find_hull(
    table: dict[tuple[int, int, int, int], int],
    m: int,
    n: int,
    a: int,
    b: int,
    e: int,
    opp_min: int,
) -> tuple[int, int, int] | None:
    lb_rem, cap_rem = get_lb(table, m - 1, n, a, b), cap(m - 1, n)
    pts: list[tuple[int, int]] = []
    for d in range(max(0, e - cap_rem), min(n, max(0, e - lb_rem)) + 1):
        o = opt_for_deg(table, m, n, a, b, e, opp_min, lb_rem, cap_rem, d)
        if o is not None:
            pts.append((o[0], o[3]))
    if not pts:
        return (0, 0, 1)
    if e < m * pts[0][0]:
        return (0, -1, pts[0][0])
    if e > m * pts[-1][0]:
        return (0, 1, -pts[-1][0])
    hull: list[tuple[int, int]] = []
    for p in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            x3, y3 = p
            if (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1) <= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    q = e // n
    budget = m * e + n * q * (q + 1) - (2 * q + 1) * e
    if len(hull) == 1:
        x0, y0 = hull[0]
        if budget < m * y0:
            return (1, 0, y0)
        return None
    for idx in range(len(hull) - 1):
        x1, y1 = hull[idx]
        x2, y2 = hull[idx + 1]
        A = x2 - x1
        s = y2 - y1
        c = x2 * y1 - x1 * y2
        if A * budget < s * e + m * c:
            assert all(s * d + c <= A * y for d, y in pts)
            return (A, s, c)
    return None


def check_dp_side(
    table: dict[tuple[int, int, int, int], int],
    m: int,
    n: int,
    a: int,
    b: int,
    e: int,
    opp_min: int,
) -> bool:
    lb_rem, cap_rem = get_lb(table, m - 1, n, a, b), cap(m - 1, n)
    opts = [
        o
        for d in range(max(0, e - cap_rem), min(n, max(0, e - lb_rem)) + 1)
        if (o := opt_for_deg(table, m, n, a, b, e, opp_min, lb_rem, cap_rem, d)) is not None
    ]
    tbl: list[int | None] = [0] + [None] * e
    for _ in range(m):
        nxt: list[int | None] = [None] * (e + 1)
        for d, _, max_x, _ in opts:
            for k in range(e - d + 1):
                v = tbl[k]
                if v is not None:
                    cand = v + max_x
                    cur = nxt[k + d]
                    if cur is None or cand > cur:
                        nxt[k + d] = cand
        tbl = nxt
    max_loss = tbl[e]
    if max_loss is None:
        return True
    q = e // n
    return max_loss + n * (q * (q + 1)) < (2 * q + 1) * e


def check_farkas(
    table: dict[tuple[int, int, int, int], int],
    m: int,
    n: int,
    a: int,
    b: int,
    e: int,
    r_min: int,
    c_min: int,
    y_eq: list[int],
    y_ub: list[int],
) -> bool:
    lb_rem_r, cap_rem_r = get_lb(table, m - 1, n, a, b), cap(m - 1, n)
    lb_rem_c, cap_rem_c = get_lb(table, n - 1, m, b, a), cap(n - 1, m)
    r_opts = [
        o
        for d in range(max(0, e - cap_rem_r), min(n, max(0, e - lb_rem_r)) + 1)
        if (o := opt_for_deg(table, m, n, a, b, e, c_min, lb_rem_r, cap_rem_r, d)) is not None
    ]
    c_opts = [
        o
        for d in range(max(0, e - cap_rem_c), min(m, max(0, e - lb_rem_c)) + 1)
        if (o := opt_for_deg(table, n, m, b, a, e, r_min, lb_rem_c, cap_rem_c, d)) is not None
    ]
    n_r, n_c = len(r_opts), len(c_opts)
    if len(y_eq) != 4 + n_r + n_c or len(y_ub) != 2 + 2 * n_r + 2 * n_c:
        return False
    if min(y_ub) < 0:
        return False
    y_r0, y_r1, y_c0, y_c1 = y_eq[:4]
    u_rp, u_cp = y_ub[:2]
    rhs = m * y_r0 + e * y_r1 + n * y_c0 + e * y_c1 + choose2(n) * u_rp + choose2(m) * u_cp
    if rhs >= 0:
        return False
    for i, (r, min_x, max_x, _) in enumerate(r_opts):
        val = (
            y_r0
            + r * y_r1
            + choose2(r) * u_rp
            - r * y_eq[4 + i]
            - max_x * y_ub[2 + 2 * i]
            + min_x * y_ub[2 + 2 * i + 1]
        )
        if val < 0:
            return False
    for j, (c, min_x, max_x, _) in enumerate(c_opts):
        val = (
            y_c0
            + c * y_c1
            + choose2(c) * u_cp
            - c * y_eq[4 + n_r + j]
            - max_x * y_ub[2 + 2 * n_r + 2 * j]
            + min_x * y_ub[2 + 2 * n_r + 2 * j + 1]
        )
        if val < 0:
            return False
    for i, (r, _, _, _) in enumerate(r_opts):
        for j, (c, _, _, _) in enumerate(c_opts):
            val = (
                y_eq[4 + i]
                + y_eq[4 + n_r + j]
                + c * (y_ub[2 + 2 * i] - y_ub[2 + 2 * i + 1])
                + r * (y_ub[2 + 2 * n_r + 2 * j] - y_ub[2 + 2 * n_r + 2 * j + 1])
            )
            if val < 0:
                return False
    return True


def fmt_int(x: int) -> str:
    return f"({x})" if x < 0 else str(x)


def fmt_int_list(xs: list[int]) -> str:
    return "[" + ",".join(str(x) for x in xs) + "]"


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Generate Lean 4 certificate modules for BR(2, 9) <= 37 from a compact JSON certificate."
    )
    parser.add_argument(
        "--input",
        type=Path,
        required=True,
        help="Path to the input compact JSON certificate file.",
    )
    parser.add_argument(
        "--output-dir",
        type=Path,
        required=True,
        help="Directory where BR29Tables.lean, BR29Check2..9.lean, and BR29Cert.lean will be written.",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    input_path: Path = args.input
    out_dir: Path = args.output_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    raw_bytes = input_path.read_bytes()
    input_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    raw = json.loads(raw_bytes)
    assert raw["max_dim"] == 37

    # Compute exact dependency cone for {(31, 36, 9, 8), (32, 36, 9, 8)}
    t0: dict[tuple[int, int, int, int], int] = {}
    needed: dict[tuple[int, int, int, int], set[tuple[int, int, int, int]]] = defaultdict(set)
    for m, n, a, b, v in raw["claims"]:
        u = (m, n, a, b)
        rec = needed[u]
        u_r = get_lb(t0, m - 1, n, a, b)
        u_c = get_lb(t0, n - 1, m, b, a)
        a1 = (m * u_r + m - 2) // (m - 1) if u_r > 0 else 0
        a2 = (n * u_c + n - 2) // (n - 1) if u_c > 0 else 0
        if (m - 1, n, a, b) in t0:
            rec.add(min((m - 1, n, a, b), flip((m - 1, n, a, b))))
        if (n - 1, m, b, a) in t0:
            rec.add(min((n - 1, m, b, a), flip((n - 1, m, b, a))))
        for e in range(max(a1, a2), min(v, cap(m, n) + 1)):
            for mm, nn, aa, bb in (u, flip(u)):
                l_rem = get_lb(t0, mm - 1, nn, aa, bb)
                for r in range(max(0, e - cap(mm - 1, nn)), min(nn, max(0, e - l_rem)) + 1):
                    if (mm - 1, nn - r, aa - 1, bb) in t0:
                        rec.add(min((mm - 1, nn - r, aa - 1, bb), flip((mm - 1, nn - r, aa - 1, bb))))
        t0[u] = t0[flip(u)] = v

    targets = {(32, 36, 9, 8), (31, 36, 9, 8)}
    take = set(targets)
    for m, n, a, b, v in reversed(raw["claims"]):
        u = (m, n, a, b)
        if u in take:
            take.update(needed[u])

    cone_claims = [x for x in raw["claims"] if tuple(x[:4]) in take]
    duals = raw["farkas_duals"]

    # Build full static lookup table for all cone_claims (canonicalized, plus flip).
    # In our static strong-induction proof, every lookup strictly decreases m + n,
    # so the proof for (m, n, a, b) only sees claims with m' + n' < m + n.
    full_table: dict[tuple[int, int, int, int], int] = {}
    packed_lb: dict[tuple[int, int], int] = {(a, b): 0 for a in range(2, 10) for b in range(2, 10)}
    for m, n, a, b, v in cone_claims:
        assert 2 <= m <= n <= 37 and 2 <= a <= 9 and 2 <= b <= 9
        assert (m < n) or (m == n and a <= b)
        assert 0 < v < 16384
        full_table[(m, n, a, b)] = v
        full_table[(n, m, b, a)] = v
        idx = m * 38 + n
        assert ((packed_lb[(a, b)] >> (14 * idx)) & 16383) == 0
        packed_lb[(a, b)] |= v << (14 * idx)

    assert full_table[(36, 32, 8, 9)] == 10000
    assert full_table[(36, 31, 8, 9)] == 198

    # Pack cap(m, n) for 1 <= m <= n <= 37 into 12-bit slots at idx = m * 38 + n
    packed_cap = 0
    for m in range(1, 38):
        for n in range(m, 38):
            c_val = cap(m, n)
            assert c_val < 4096
            idx = m * 38 + n
            packed_cap |= c_val << (12 * idx)
    assert cap(37, 37) == 239

    # Generate proof steps using full_table
    stats: Counter[str] = Counter()
    bucket_lines: dict[tuple[int, int], list[str]] = defaultdict(list)

    for m, n, a, b, v in cone_claims:
        u = (m, n, a, b)
        u_r = get_lb(full_table, m - 1, n, a, b)
        u_c = get_lb(full_table, n - 1, m, b, a)
        inf_r = cap(m - 1, n) < u_r
        inf_c = cap(n - 1, m) < u_c
        floor_r = 10000 if inf_r else (0 if u_r == 0 else (m * u_r + m - 2) // (m - 1))
        floor_c = 10000 if inf_c else (0 if u_c == 0 else (n * u_c + n - 2) // (n - 1))

        if floor_r >= v:
            stats["avgRow"] += 1
            bucket_lines[(a, b)].append(f"  ⟨{m},{n},{a},{b},{v},.avgRow⟩")
            continue
        if floor_c >= v:
            stats["avgCol"] += 1
            bucket_lines[(a, b)].append(f"  ⟨{m},{n},{a},{b},{v},.avgCol⟩")
            continue

        use_col = floor_c > floor_r
        floor = floor_c if use_col else floor_r
        stop = min(v, cap(m, n) + 1)
        stats["bySteps"] += 1
        ep_strs: list[str] = []

        for e in range(floor, stop):
            key = f"{m},{n},{a},{b},{e}"
            r_min0 = max(0, e - cap(m - 1, n))
            c_min0 = max(0, e - cap(n - 1, m))

            h_r0 = find_hull(full_table, m, n, a, b, e, c_min0)
            if h_r0 is not None:
                A, s, c = h_r0
                stats["e_hullRow_nostab"] += 1
                ep_strs.append(f".hullRow false {fmt_int(A)} {fmt_int(s)} {fmt_int(c)}")
                continue

            h_c0 = find_hull(full_table, n, m, b, a, e, r_min0)
            if h_c0 is not None:
                A, s, c = h_c0
                stats["e_hullCol_nostab"] += 1
                ep_strs.append(f".hullCol false {fmt_int(A)} {fmt_int(s)} {fmt_int(c)}")
                continue

            st = stabilize(full_table, m, n, a, b, e)
            if st is None:
                stats["e_rangeEmpty"] += 1
                ep_strs.append(".rangeEmpty")
                continue

            r_min, c_min = st

            h_r1 = find_hull(full_table, m, n, a, b, e, c_min)
            if h_r1 is not None:
                A, s, c = h_r1
                stats["e_hullRow_stab"] += 1
                ep_strs.append(f".hullRow true {fmt_int(A)} {fmt_int(s)} {fmt_int(c)}")
                continue

            h_c1 = find_hull(full_table, n, m, b, a, e, r_min)
            if h_c1 is not None:
                A, s, c = h_c1
                stats["e_hullCol_stab"] += 1
                ep_strs.append(f".hullCol true {fmt_int(A)} {fmt_int(s)} {fmt_int(c)}")
                continue

            if check_dp_side(full_table, m, n, a, b, e, c_min0):
                stats["e_dpRow_nostab"] += 1
                ep_strs.append(".dpRow false")
                continue

            if check_dp_side(full_table, n, m, b, a, e, r_min0):
                stats["e_dpCol_nostab"] += 1
                ep_strs.append(".dpCol false")
                continue

            if check_dp_side(full_table, m, n, a, b, e, c_min):
                stats["e_dpRow_stab"] += 1
                ep_strs.append(".dpRow true")
                continue

            if check_dp_side(full_table, n, m, b, a, e, r_min):
                stats["e_dpCol_stab"] += 1
                ep_strs.append(".dpCol true")
                continue

            if key in duals:
                y_eq = duals[key]["y_eq"]
                y_ub = duals[key]["y_ub"]
                if not check_farkas(full_table, m, n, a, b, e, r_min, c_min, y_eq, y_ub):
                    raise RuntimeError(f"Farkas check failed on {key}")
                stats["e_farkas"] += 1
                ep_strs.append(f".farkas {fmt_int_list(y_eq)} {fmt_int_list(y_ub)}")
                continue

            raise RuntimeError(f"No proof found for {u} e={e}")

        uc_str = "true" if use_col else "false"
        eps_body = ", ".join(ep_strs)
        bucket_lines[(a, b)].append(f"  ⟨{m},{n},{a},{b},{v},.bySteps {uc_str} {floor} [{eps_body}]⟩")

    # 1. Emit BR29Tables.lean
    tbl_lines = [
        "import FlowDual",
        "set_option maxRecDepth 4096",
        "set_option maxHeartbeats 2000000",
        "",
        "open FlowDual",
        "",
        "namespace BR29Tables",
        "",
        f"def capTbl : Nat := 0x{packed_cap:x}",
        "",
        "def capFn (m n : Nat) : Nat := slot12 capTbl (m * 38 + n)",
        "",
        "theorem caps_ok : checkAllCaps capFn = true := by decide +kernel",
        "",
        "theorem caps_valid : CapsValidFn capFn := checkAllCaps_sound caps_ok",
        "",
    ]
    for a in range(2, 10):
        for b in range(2, 10):
            v = packed_lb[(a, b)]
            hex_lit = "0" if v == 0 else f"0x{v:x}"
            tbl_lines.append(f"def lbTbl_{a}_{b} : Nat := {hex_lit}")
    tbl_lines.append("")
    for a in range(2, 10):
        tbl_lines.append(
            f"def lbTblRow{a} (b : Nat) : Nat :=\n"
            f"  cond (Nat.ble b 5)\n"
            f"    (cond (Nat.ble b 3) (cond (Nat.beq b 2) lbTbl_{a}_2 lbTbl_{a}_3) (cond (Nat.beq b 4) lbTbl_{a}_4 lbTbl_{a}_5))\n"
            f"    (cond (Nat.ble b 7) (cond (Nat.beq b 6) lbTbl_{a}_6 lbTbl_{a}_7) (cond (Nat.beq b 8) lbTbl_{a}_8 lbTbl_{a}_9))"
        )
    tbl_lines.append("")
    tbl_lines.append(
        "def lbTblOf (a b : Nat) : Nat :=\n"
        "  cond (Nat.ble a 5)\n"
        "    (cond (Nat.ble a 3) (cond (Nat.beq a 2) (lbTblRow2 b) (lbTblRow3 b)) (cond (Nat.beq a 4) (lbTblRow4 b) (lbTblRow5 b)))\n"
        "    (cond (Nat.ble a 7) (cond (Nat.beq a 6) (lbTblRow6 b) (lbTblRow7 b)) (cond (Nat.beq a 8) (lbTblRow8 b) (lbTblRow9 b)))"
    )
    tbl_lines.append("")
    tbl_lines.append("def lbFn (m n a b : Nat) : Nat := slot14 (lbTblOf a b) (m * 38 + n)")
    tbl_lines.append("")
    tbl_lines.append("end BR29Tables")
    tbl_lines.append("")
    (out_dir / "BR29Tables.lean").write_text("\n".join(tbl_lines), encoding="utf-8")

    # 2. Emit BR29Check2.lean .. BR29Check9.lean
    for a in range(2, 10):
        chk_lines = [
            "import FlowDual",
            "import BR29Tables",
            "set_option maxRecDepth 8192",
            "set_option maxHeartbeats 8000000",
            "",
            "open FlowDual",
            "open BR29Tables",
            "",
            f"namespace BR29Check{a}",
            "",
        ]
        for b in range(2, 10):
            items = bucket_lines.get((a, b), [])
            if not items:
                chk_lines.append(f"theorem ok_{a}_{b} : checkBucket capFn lbFn {a} {b} lbTbl_{a}_{b} [] = true := by decide +kernel")
            else:
                sub_size = 150
                if len(items) <= sub_size:
                    chk_lines.append(f"private def claims_{a}_{b} : List Claim := [")
                    chk_lines.append(",\n".join(items))
                    chk_lines.append("]")
                else:
                    snames = []
                    for s_i in range(0, len(items), sub_size):
                        sn = f"claims_{a}_{b}_{s_i // sub_size}"
                        snames.append(sn)
                        chk_lines.append(f"private def {sn} : List Claim := [")
                        chk_lines.append(",\n".join(items[s_i : s_i + sub_size]))
                        chk_lines.append("]")
                    chk_lines.append(f"private def claims_{a}_{b} : List Claim := " + " ++ ".join(snames))
                chk_lines.append(
                    f"theorem ok_{a}_{b} : checkBucket capFn lbFn {a} {b} lbTbl_{a}_{b} claims_{a}_{b} = true := by decide +kernel"
                )
            chk_lines.append(
                f"theorem cover_{a}_{b} : BucketCovered capFn lbFn {a} {b} lbTbl_{a}_{b} := checkBucket_sound ok_{a}_{b}"
            )
            chk_lines.append("")
        chk_lines.append(f"end BR29Check{a}")
        chk_lines.append("")
        (out_dir / f"BR29Check{a}.lean").write_text("\n".join(chk_lines), encoding="utf-8")

    # 3. Emit BR29Cert.lean
    cert_lines = [
        "import FlowDual",
        "import BR29Tables",
    ]
    for a in range(2, 10):
        cert_lines.append(f"import BR29Check{a}")
    cert_lines += [
        "set_option maxHeartbeats 2000000",
        "",
        "open FlowDual",
        "open BR29Tables",
        "",
        "namespace BR29Cert",
        "",
        "theorem lbs_valid : LbsValidFn lbFn := by",
        "  apply lbsValidFn_of_cover caps_valid",
        "  intro m n a b hm hn ha2 ha10 hb2 hb10 hne",
        "  match a, ha2, ha10 with",
    ]
    for a in range(2, 10):
        cert_lines.append(f"  | {a}, _, _ =>")
        cert_lines.append("    match b, hb2, hb10 with")
        for b in range(2, 10):
            cert_lines.append(f"    | {b}, _, _ => exact BR29Check{a}.cover_{a}_{b} m n hm hn hne")
        cert_lines.append("    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega")
    cert_lines += [
        "  | 0, h, _ | 1, h, _ | _ + 10, _, h => omega",
        "",
        "theorem cap_37_37_val : getCapFn capFn 37 37 = 239 := by decide +kernel",
        "theorem lb_36_32_val : getLbFn lbFn 36 32 8 9 = 10000 := by decide +kernel",
        "theorem lb_36_31_val : getLbFn lbFn 36 31 8 9 = 198 := by decide +kernel",
        "",
        "theorem cap_37_37_le_239 : Cap 37 37 239 := by",
        "  rw [← cap_37_37_val]",
        "  exact caps_valid 37 37",
        "",
        "theorem bound_36_32_8_9_unsat : Bound 36 32 8 9 10000 := by",
        "  rw [← lb_36_32_val]",
        "  exact lbs_valid 36 32 8 9",
        "",
        "theorem bound_36_31_8_9_ge_198 : Bound 36 31 8 9 198 := by",
        "  rw [← lb_36_31_val]",
        "  exact lbs_valid 36 31 8 9",
        "",
        "end BR29Cert",
        "",
    ]
    (out_dir / "BR29Cert.lean").write_text("\n".join(cert_lines), encoding="utf-8")

    print(f"Generated BR29Tables.lean, BR29Check2..9.lean, and BR29Cert.lean in {out_dir}")
    print(f"input SHA-256: {input_sha256}")
    print(f"cap entries packed: {37 * 38 // 2}")
    print(f"cone_claims: {len(cone_claims)}")
    print("Stats:", dict(stats))


if __name__ == "__main__":
    main()
