#!/usr/bin/env python3
"""
Standalone exact verifier for bipartite Ramsey bounds.

Checks:
1. Bipartite Ramsey lower-bound witnesses: m x n binary matrix avoiding red K_{2,2}
   (no two rows share >= 2 ones) and blue K_{a,b} (no a rows share >= b zeros).
   Zero symmetry pruning. Exact exhaustive verification over all C(m, a) row subsets
   (or C(n, b) column subsets when smaller).
2. Exact-integer coupled-flow Farkas / DP upper-bound certificates:
   - Strict JSON parsing (rejects duplicate keys, floats and NaN/Inf).
     Certificate integer fields also exclude booleans.
   - Independent exact recomputation of Zarankiewicz upper cap table cap(m, n)
     via Kovari-Sos-Turan double counting + averaging (no trusted cap table).
   - Independent degree-band tightening, exact-integer Farkas dual verification
     (nonnegative inequality multipliers, nonnegative variable slacks, strictly
     negative RHS), and exact DP maximum-loss vs minimum-square-sum contradiction.
3. Short terminal arithmetic verification for BR(2,9) <= 37 from (36,32,8,9) UNSAT
   and L(36,31,8,9) >= 198.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import sys
from typing import Any


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _unique_pairs(items: list[tuple[str, Any]]) -> dict[str, Any]:
    out = dict(items)
    require(len(out) == len(items), "duplicate JSON key")
    return out


def _reject_non_int(token: str) -> Any:
    raise ValueError(f"non-integer JSON token rejected: {token}")


def load_strict_json(path: Path) -> Any:
    return json.loads(
        path.read_bytes(),
        object_pairs_hook=_unique_pairs,
        parse_float=_reject_non_int,
        parse_constant=_reject_non_int,
    )


def load_matrix_file(path: Path) -> list[list[int]]:
    raw_lines = [ln.strip() for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    require(len(raw_lines) > 0, "empty matrix file")
    rows: list[list[int]] = []
    width = len(raw_lines[0])
    require(width > 0, "empty row")
    for idx, line in enumerate(raw_lines):
        require(len(line) == width, f"jagged row {idx}: len {len(line)} != {width}")
        row: list[int] = []
        for ch in line:
            require(ch in ("0", "1"), f"invalid matrix character {ch!r} in row {idx}")
            row.append(1 if ch == "1" else 0)
        rows.append(row)
    return rows


def verify_witness_matrix(
    rows: list[list[int]],
    a: int,
    b: int,
    check_maximal: bool = True,
) -> dict[str, Any]:
    m = len(rows)
    require(m > 0, "zero rows")
    n = len(rows[0])
    require(n > 0, "zero cols")
    for idx, r in enumerate(rows):
        require(len(r) == n, f"jagged row {idx}")
        for val in r:
            require(type(val) is int and val in (0, 1), f"non-binary entry {val!r}")

    row_masks = []
    for r in rows:
        mask = 0
        for j, val in enumerate(r):
            if val:
                mask |= 1 << j
        row_masks.append(mask)

    # 1. Exact check for red K_{2,2}
    for i in range(m):
        mi = row_masks[i]
        for j in range(i + 1, m):
            common_red = (mi & row_masks[j]).bit_count()
            if common_red >= 2:
                cols = [c for c in range(n) if ((mi & row_masks[j]) >> c) & 1]
                raise ValueError(
                    f"red K_{{2,2}} found on rows ({i},{j}) and cols ({cols[0]},{cols[1]})"
                )

    # 2. Exact check for blue K_{a,b} with zero symmetry pruning
    full_col_mask = (1 << n) - 1
    blue_row_masks = [full_col_mask ^ rm for rm in row_masks]

    # Choose the smaller combination space between C(m, a) and C(n, b)
    # Both are mathematically identical without any symmetry pruning.
    from math import comb

    use_rows = comb(m, a) <= comb(n, b)
    max_common_blue = 0
    subsets_checked = 0

    if use_rows:
        # Exact recursive branch-and-bound ONLY prunes when partial intersection < b
        # (monotone: adding more rows can only shrink common blue columns).
        if comb(m, a) <= 10_000_000:
            # Only direct enumeration reports the exact maximum. The other
            # branches use -1 to indicate that only avoidance was tested.
            if comb(m, a) <= 500_000:
                for comb_rows in combinations(range(m), a):
                    subsets_checked += 1
                    inter = full_col_mask
                    for r in comb_rows:
                        inter &= blue_row_masks[r]
                    cnt = inter.bit_count()
                    if cnt > max_common_blue:
                        max_common_blue = cnt
                    if cnt >= b:
                        cols = [c for c in range(n) if (inter >> c) & 1][:b]
                        raise ValueError(
                            f"blue K_{{{a},{b}}} found on rows {comb_rows} and cols {tuple(cols)}"
                        )
            else:
                def dfs_rows(start: int, picked: int, inter: int, chosen: list[int]) -> None:
                    nonlocal max_common_blue, subsets_checked
                    cnt = inter.bit_count()
                    if cnt < b:
                        return
                    if picked == a:
                        subsets_checked += 1
                        cols = [c for c in range(n) if (inter >> c) & 1][:b]
                        raise ValueError(
                            f"blue K_{{{a},{b}}} found on rows {tuple(chosen)} and cols {tuple(cols)}"
                        )
                    rem = a - picked
                    for r in range(start, m - rem + 1):
                        chosen.append(r)
                        dfs_rows(r + 1, picked + 1, inter & blue_row_masks[r], chosen)
                        chosen.pop()

                dfs_rows(0, 0, full_col_mask, [])
                subsets_checked = comb(m, a)
                max_common_blue = -1  # pruned exact proof (< b everywhere)
        else:
            def dfs_rows_big(start: int, picked: int, inter: int, chosen: list[int]) -> None:
                if inter.bit_count() < b:
                    return
                if picked == a:
                    cols = [c for c in range(n) if (inter >> c) & 1][:b]
                    raise ValueError(
                        f"blue K_{{{a},{b}}} found on rows {tuple(chosen)} and cols {tuple(cols)}"
                    )
                rem = a - picked
                for r in range(start, m - rem + 1):
                    chosen.append(r)
                    dfs_rows_big(r + 1, picked + 1, inter & blue_row_masks[r], chosen)
                    chosen.pop()

            dfs_rows_big(0, 0, full_col_mask, [])
            subsets_checked = comb(m, a)
            max_common_blue = -1
    else:
        full_row_mask = (1 << m) - 1
        col_masks = []
        for c in range(n):
            mask = 0
            for r in range(m):
                if rows[r][c]:
                    mask |= 1 << r
            col_masks.append(mask)
        blue_col_masks = [full_row_mask ^ cm for cm in col_masks]

        def dfs_cols(start: int, picked: int, inter: int, chosen: list[int]) -> None:
            if inter.bit_count() < a:
                return
            if picked == b:
                rs = [r for r in range(m) if (inter >> r) & 1][:a]
                raise ValueError(
                    f"blue K_{{{a},{b}}} found on rows {tuple(rs)} and cols {tuple(chosen)}"
                )
            rem = b - picked
            for c in range(start, n - rem + 1):
                chosen.append(c)
                dfs_cols(c + 1, picked + 1, inter & blue_col_masks[c], chosen)
                chosen.pop()

        dfs_cols(0, 0, full_row_mask, [])
        subsets_checked = comb(n, b)
        max_common_blue = -1

    edges = sum(rm.bit_count() for rm in row_masks)
    addable_c4_free = None
    if check_maximal:
        addable = 0
        for r in range(m):
            for c in range(n):
                if not ((row_masks[r] >> c) & 1):
                    new_rm = row_masks[r] | (1 << c)
                    ok = True
                    for r2 in range(m):
                        if r2 != r and (new_rm & row_masks[r2]).bit_count() >= 2:
                            ok = False
                            break
                    if ok:
                        addable += 1
        addable_c4_free = addable

    return {
        "m": m,
        "n": n,
        "a": a,
        "b": b,
        "red_edges": edges,
        "row_degrees": [rm.bit_count() for rm in row_masks],
        "subsets_checked": subsets_checked,
        "max_common_blue": max_common_blue,
        "addable_c4_free_edges": addable_c4_free,
    }


def min_sum_squares(k: int, e: int) -> int:
    q, r = divmod(e, k)
    return k * q * q + r * (2 * q + 1)


@cache
def exact_cap(m: int, n: int) -> int:
    if m * n == 0:
        return 0
    upper = m * n
    if m > 1:
        upper = min(upper, m * exact_cap(m - 1, n) // (m - 1))
    if n > 1:
        upper = min(upper, n * exact_cap(m, n - 1) // (n - 1))
    while (
        min_sum_squares(m, upper) - upper > n * (n - 1)
        or min_sum_squares(n, upper) - upper > m * (m - 1)
    ):
        upper -= 1
    return upper


def _flip(u: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    m, n, a, b = u
    return (n, m, b, a)


def _lookup_L(table: dict[tuple[int, int, int, int], int], m: int, n: int, a: int, b: int) -> int:
    if m < a or n < b:
        return 0
    if a == 1:
        return m * (n - b + 1)
    if b == 1:
        return n * (m - a + 1)
    return table.get((m, n, a, b), 0)


def _avg_lb(table: dict[tuple[int, int, int, int], int], u: tuple[int, int, int, int]) -> int:
    m, n, a, b = u
    return (m * _lookup_L(table, m - 1, n, a, b) + m - 2) // (m - 1)


def _degree_bands(
    table: dict[tuple[int, int, int, int], int],
    u: tuple[int, int, int, int],
    e: int,
    cap_fn=exact_cap,
) -> dict[int, tuple[int, int]]:
    m, n, a, b = u
    out: dict[int, tuple[int, int]] = {}
    lo_d = max(0, e - cap_fn(m - 1, n))
    hi_d = min(n, e - _lookup_L(table, m - 1, n, a, b))
    for d in range(lo_d, hi_d + 1):
        lo = max(d, e - cap_fn(m - 1, n - d))
        hi = min(d + m - 1, e - _lookup_L(table, m - 1, n - d, a - 1, b))
        if lo <= hi:
            out[d] = (lo, hi)
    return out


def _tighten_bands(
    A: dict[int, tuple[int, int]],
    B: dict[int, tuple[int, int]],
) -> tuple[dict[int, tuple[int, int]], dict[int, tuple[int, int]]]:
    while A and B:
        minB = min(B)
        minA = min(A)
        A2 = {d: (max(lo, d * minB), hi) for d, (lo, hi) in A.items() if d * minB <= hi}
        B2 = {c: (max(lo, c * minA), hi) for c, (lo, hi) in B.items() if c * minA <= hi}
        if A2 == A and B2 == B:
            break
        A, B = A2, B2
    return A, B


def _pairs(x: int) -> int:
    return x * (x - 1) // 2


def _check_farkas_dual(
    u: tuple[int, int, int, int],
    e: int,
    A: dict[int, tuple[int, int]],
    B: dict[int, tuple[int, int]],
    w: Any,
) -> tuple[int, int]:
    require(isinstance(w, dict) and set(w.keys()) == {"y_eq", "y_ub"}, "invalid dual schema")
    y = w["y_eq"]
    z = w["y_ub"]
    k = len(A) + len(B)
    require(type(y) is list and type(z) is list, "dual vectors must be lists")
    require(len(y) == 4 + k and len(z) == 2 + 2 * k, "dual vector length mismatch")
    require(all(type(x) is int for x in y) and all(type(x) is int for x in z), "non-integer dual entry")
    require(min(z) >= 0, "negative inequality multiplier")

    m, n, _, _ = u
    rhs = (m, e, n, e, _pairs(n), _pairs(m))
    objective = sum(a * b for a, b in zip(y[:4] + z[:2], rhs, strict=True))
    require(objective < 0, f"non-negative Farkas RHS {objective} at {u}, e={e}")

    slacks: list[int] = []
    for side, (offset, X) in enumerate(((0, A), (len(A), B))):
        for h, (d, (lo, hi)) in enumerate(X.items(), offset):
            upper_w, lower_w = z[2 * h + 2], z[2 * h + 3]
            slacks.append(
                y[2 * side] + d * y[2 * side + 1] - d * y[4 + h]
                + _pairs(d) * z[side] - upper_w * hi + lower_w * lo
            )
    for i, r in enumerate(A):
        for j, c in enumerate(B, len(A)):
            slacks.append(
                y[i + 4] + y[j + 4]
                + c * (z[2 * i + 2] - z[2 * i + 3])
                + r * (z[2 * j + 2] - z[2 * j + 3])
            )
    min_slack = min(slacks)
    require(min_slack >= 0, f"negative variable slack {min_slack} at {u}, e={e}")
    return -objective, len(slacks)


def _best_loss_dp(X: dict[int, tuple[int, int]], m: int, e: int) -> int | None:
    best = {0: 0}
    for _ in range(m):
        nxt: dict[int, int] = {}
        for d, (_, hi) in X.items():
            for s, val in best.items():
                ns = s + d
                if ns <= e:
                    nv = val + hi
                    if nxt.get(ns, -1) < nv:
                        nxt[ns] = nv
        best = nxt
    return best.get(e)


def verify_farkas_cert(
    data: Any,
    target: tuple[int, int, int, int] = (37, 37, 9, 9),
    expected_val: int = 10000,
) -> dict[str, Any]:
    require(
        isinstance(data, dict) and set(data.keys()) == {"claims", "farkas_duals", "max_dim"},
        "certificate top-level keys must be {claims, farkas_duals, max_dim}",
    )
    max_dim = data["max_dim"]
    require(type(max_dim) is int and max_dim >= max(target[0], target[1]), "invalid max_dim")
    claims = data["claims"]
    duals_in = data["farkas_duals"]
    require(type(claims) is list and type(duals_in) is dict, "invalid claims/duals container")

    table: dict[tuple[int, int, int, int], int] = {}
    duals = dict(duals_in)
    counts: Counter[str] = Counter()
    margins: list[int] = []

    for line in claims:
        require(
            type(line) is list and len(line) == 5 and all(type(x) is int for x in line),
            f"invalid claim entry: {line!r}",
        )
        m, n, a, b, v = line
        u = (m, n, a, b)
        require(
            2 <= a <= m <= max_dim and 2 <= b <= n <= max_dim and u <= _flip(u) and u not in table,
            f"invalid or duplicate claim key {u}",
        )
        c_mn = exact_cap(m, n)
        require(0 < v <= c_mn or v == 10000, f"claim bound {v} out of range for {u} (cap={c_mn})")

        limit = min(v, c_mn + 1)
        start = min(limit, max(_avg_lb(table, u), _avg_lb(table, _flip(u))))
        counts["averaging"] += start

        for e in range(start, limit):
            key = f"{m},{n},{a},{b},{e}"
            A, B = _tighten_bands(_degree_bands(table, u, e), _degree_bands(table, _flip(u), e))
            if key in duals:
                require(bool(A) and bool(B), f"dual supplied for empty support at {key}")
                margin, n_cols = _check_farkas_dual(u, e, A, B, duals.pop(key))
                margins.append(margin)
                counts["dual_columns"] += n_cols
                method = "dual"
            elif not A or not B:
                method = "empty_support"
            else:
                for X, h, w in ((A, m, n), (B, n, m)):
                    max_loss = _best_loss_dp(X, h, e)
                    if max_loss is None:
                        method = "unattainable_sum"
                        break
                    if max_loss < min_sum_squares(w, e):
                        method = "square_contradiction"
                        break
                else:
                    raise ValueError(f"unexplained feasible edge count at {u}, e={e}")
            counts[method] += 1

        counts["claims"] += 1
        if v == 10000:
            counts["unsat"] += 1
        table[u] = table[_flip(u)] = v

    require(len(duals) == 0, f"{len(duals)} unconsumed dual(s) remaining")
    got = table.get(target)
    require(got is not None and got >= expected_val, f"target {target} bound {got} < {expected_val}")

    return {
        "max_dim": max_dim,
        "claims": counts["claims"],
        "unsat_claims": counts["unsat"],
        "duals_used": counts["dual"],
        "dual_columns_checked": counts["dual_columns"],
        "min_dual_margin": min(margins) if margins else None,
        "max_dual_margin": max(margins) if margins else None,
        "target": target,
        "target_value": got,
        "table": table,
    }


def verify_terminal_br29(table: dict[tuple[int, int, int, int], int]) -> dict[str, Any]:
    require(exact_cap(37, 37) == 239, "cap(37,37) != 239")
    require(table.get((36, 32, 8, 9)) == 10000, "missing (36,32,8,9) UNSAT")
    l_36_31 = table.get((36, 31, 8, 9), 0)
    require(l_36_31 >= 198, f"L(36,31,8,9)={l_36_31} < 198")
    min_gap = None
    for k in range(18):
        upper = (37 - k) * (222 + k - 198) + 43 * k
        lower = 36 * (37 - k) + 49 * k
        gap = lower - upper
        require(gap >= 2, f"terminal gap failed at k={k}: gap={gap}")
        min_gap = gap if min_gap is None else min(min_gap, gap)
    return {"cap_37_37": 239, "L_36_31_8_9": l_36_31, "min_terminal_gap": min_gap}


def run_self_test(audit_dir: Path) -> None:
    print("=== POSITIVE CONTROLS ===")
    for fname, a, b, exp_edges in [
        ("best18_79.txt", 6, 6, 79),
        ("w6_18.txt", 6, 6, 78),
        ("cyclic24.txt", 7, 7, 120),
        ("cyclic31.txt", 8, 8, 186),
    ]:
        mat = load_matrix_file(audit_dir / fname)
        res = verify_witness_matrix(mat, a, b, check_maximal=True)
        require(res["red_edges"] == exp_edges, f"{fname} edge count mismatch")
        require(res["addable_c4_free_edges"] == 0, f"{fname} not maximal")
        print(f"PASS witness {fname}: {res['m']}x{res['n']} red={res['red_edges']} max_blue={res['max_common_blue']} maximal=True")

    compact_data = load_strict_json(audit_dir / "compact.json")
    compact_res = verify_farkas_cert(compact_data, (37, 37, 9, 9), 10000)
    term_res = verify_terminal_br29(compact_res["table"])
    print(
        f"PASS compact.json: claims={compact_res['claims']} duals={compact_res['duals_used']} "
        f"margins=[{compact_res['min_dual_margin']},{compact_res['max_dual_margin']}] terminal_min_gap={term_res['min_terminal_gap']}"
    )

    full_data = load_strict_json(audit_dir / "cert.json")
    full_res = verify_farkas_cert(full_data, (37, 37, 9, 9), 10000)
    print(
        f"PASS cert.json: claims={full_res['claims']} duals={full_res['duals_used']} "
        f"margins=[{full_res['min_dual_margin']},{full_res['max_dual_margin']}]"
    )

    print("=== HOSTILE NEGATIVE CONTROLS (ALL MUST REJECT) ===")
    import copy

    def expect_fail(label: str, fn) -> None:
        try:
            fn()
        except Exception as exc:
            print(f"REJECTED [{label}]: {exc}")
            return
        raise AssertionError(f"HOSTILE CONTROL FAILED TO REJECT: {label}")

    # 1. Near-miss negative_best18_78.txt (has blue K_{6,6})
    expect_fail("near_miss_blue_K66", lambda: verify_witness_matrix(load_matrix_file(audit_dir / "negative_best18_78.txt"), 6, 6, False))

    # 2. Planted red K_{2,2}
    def planted_red():
        m = load_matrix_file(audit_dir / "best18_79.txt")
        m[0][0] = m[0][1] = m[1][0] = m[1][1] = 1
        verify_witness_matrix(m, 6, 6, False)
    expect_fail("planted_red_K22", planted_red)

    # 3. Planted blue K_{6,6}
    def planted_blue():
        m = load_matrix_file(audit_dir / "best18_79.txt")
        for r in range(6):
            for c in range(6):
                m[r][c] = 0
        verify_witness_matrix(m, 6, 6, False)
    expect_fail("planted_blue_K66", planted_blue)

    # 4. Malformed non-binary entry
    def bad_entry():
        m = load_matrix_file(audit_dir / "best18_79.txt")
        m[0][0] = 2
        verify_witness_matrix(m, 6, 6, False)
    expect_fail("non_binary_entry", bad_entry)

    # Pick first dual key from compact_data
    first_dual_key = next(iter(compact_data["farkas_duals"]))

    # 5. Inflated claim bound
    def inflated_bound():
        d = copy.deepcopy(compact_data)
        for c in d["claims"]:
            if c[4] < 10000 and c[4] < exact_cap(c[0], c[1]):
                c[4] += 1
                break
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("inflated_claim_bound", inflated_bound)

    # 6. Negative inequality multiplier
    def neg_mult():
        d = copy.deepcopy(compact_data)
        d["farkas_duals"][first_dual_key]["y_ub"][0] = -1
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("negative_ineq_multiplier", neg_mult)

    # 7. Sign reversal on dual
    def sign_flip():
        d = copy.deepcopy(compact_data)
        d["farkas_duals"][first_dual_key]["y_eq"] = [-x for x in d["farkas_duals"][first_dual_key]["y_eq"]]
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("dual_sign_reversal", sign_flip)

    # 8. Bad variable coefficient / slack violation
    def bad_slack():
        d = copy.deepcopy(compact_data)
        d["farkas_duals"][first_dual_key]["y_eq"][0] -= 10**6
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("negative_slack", bad_slack)

    # 9. Boolean in dual vector
    def bool_dual():
        d = copy.deepcopy(compact_data)
        d["farkas_duals"][first_dual_key]["y_ub"][0] = True
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("boolean_in_dual", bool_dual)

    # 10. Float token in strict JSON
    expect_fail("float_json_token", lambda: json.loads(b'{"a": 1.0}', object_pairs_hook=_unique_pairs, parse_float=_reject_non_int, parse_constant=_reject_non_int))

    # 11. Duplicate JSON key
    expect_fail("duplicate_json_key", lambda: json.loads(b'{"a": 1, "a": 2}', object_pairs_hook=_unique_pairs, parse_float=_reject_non_int, parse_constant=_reject_non_int))

    # 12. Missing claim / dropped dependency
    def dropped_claim():
        d = copy.deepcopy(compact_data)
        d["claims"].pop(len(d["claims"]) // 2)
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("dropped_claim", dropped_claim)

    # 13. Duplicate claim key
    def dup_claim():
        d = copy.deepcopy(compact_data)
        d["claims"].append(list(d["claims"][0]))
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("duplicate_claim", dup_claim)

    # 14. Unconsumed extra dual
    def extra_dual():
        d = copy.deepcopy(compact_data)
        d["farkas_duals"]["2,2,2,2,0"] = {"y_eq": [0], "y_ub": [0]}
        verify_farkas_cert(d, (37, 37, 9, 9), 10000)
    expect_fail("unconsumed_dual", extra_dual)

    print("ALL 6 POSITIVE CONTROLS PASSED AND ALL 14 HOSTILE NEGATIVE CONTROLS REJECTED.")


def main() -> None:
    ap = argparse.ArgumentParser(description="Exact verifier for bipartite Ramsey bounds")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_w = sub.add_parser("witness", help="Verify a binary witness matrix")
    p_w.add_argument("matrix_file", type=Path)
    p_w.add_argument("--a", type=int, required=True)
    p_w.add_argument("--b", type=int, required=True)
    p_w.add_argument("--no-max", action="store_true")

    p_c = sub.add_parser("cert", help="Verify an exact-integer Farkas certificate JSON")
    p_c.add_argument("cert_file", type=Path)
    p_c.add_argument("--target", type=str, default="37,37,9,9")
    p_c.add_argument("--val", type=int, default=10000)

    p_t = sub.add_parser("selftest", help="Run all positive and hostile negative controls")
    p_t.add_argument("--audit-dir", type=Path, required=True)

    args = ap.parse_args()
    if args.cmd == "witness":
        mat = load_matrix_file(args.matrix_file)
        res = verify_witness_matrix(mat, args.a, args.b, check_maximal=not args.no_max)
        print(json.dumps(res, indent=2))
    elif args.cmd == "cert":
        tgt = tuple(int(x) for x in args.target.split(","))
        require(len(tgt) == 4, "target must be m,n,a,b")
        data = load_strict_json(args.cert_file)
        res = verify_farkas_cert(data, tgt, args.val)
        res_out = {k: v for k, v in res.items() if k != "table"}
        print(json.dumps(res_out, indent=2))
    elif args.cmd == "selftest":
        run_self_test(args.audit_dir)


if __name__ == "__main__":
    main()
