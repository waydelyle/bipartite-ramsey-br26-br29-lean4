# Lean bounds for BR(2,6) and BR(2,9) with computer-assisted BR(2,6) <= 20 conditional in Lean on (18,13,4,6) UNSAT

Wayde Lyle, Independent (Isle of Man), ORCID 0009-0002-3379-4540

**Pass 2** proves `19 <= BR(2,6) <= 21` and `34 <= BR(2,9) <= 37` in pure Lean 4.36.0. The improvement to **`19 <= BR(2,6) <= 20` is computer-assisted**. Lean proves the order-20 implication with the explicit premise `∀ M, ¬ IsValidMatrix 18 13 4 6 M`. Exact integer checks and exhaustive C++20 enumeration establish that premise outside Lean. Neither interval gives an exact value.

The [report](FINAL_REPORT.md) explains the proofs, historical baselines and literature caveat. The [rectangle proof](br26_le20_suite/PROOF20.md) derives the 14 search profiles.

![Intervals by source and the loss inequality at order 37](figures/pass2_bipartite_ramsey_summary.png)

## What changed

| Result | P1 | P2 (Alert #66) | Pass 2 |
|---|---|---|---|
| BR(2,6) lower bound | 18 | 19 in Lean | Same lower bound and 79-edge witness |
| BR(2,6) upper bound | 22 by exact integer certificate outside Lean | 22 inherited | 21 in Lean, 20 with exhaustive C++ |
| BR(2,7) | [25, 26] | 25 in Lean | No export |
| BR(2,8) | 32 outside Lean | 32 in Lean | No export |
| BR(2,9) lower bound | 34 by explicit witness | 34 inherited | Lean proof of P1's bound |
| BR(2,9) upper bound | 38 | 37 by integer certificate outside Lean | Lean proof of P2's bound |

Both numerical bounds for BR(2,9) are earlier results. Pass 2 contributes their pure Lean formalizations. The two BR(2,6) upper arguments use no matrix search in the square endgame, with a kernel-checked finite derangement lemma. The external rectangle search uses two strategies sharing pruning code and a separately written verifier. Earlier SAT cross-checks covered 3 of 14 profiles. The release uses exhaustive C++ for the exclusion and requires no SAT software.

- **P1**. Wayde Lyle (2026-12-29). *Exact Determination of the Bipartite Ramsey Number BR(2, 8) = 32 and Unconditional Tighter Bounds on BR(2, 6) through BR(2, 10)*. [waydelyle/bipartite-ramsey-br28-exact-32](https://github.com/waydelyle/bipartite-ramsey-br28-exact-32). [doi:10.5281/zenodo.25770140](https://doi.org/10.5281/zenodo.25770140).
- **P2 (Alert #66)**. Wayde Lyle (2026-12-30). *Kernel-Checked Lean 4.36.0 Proofs of BR(2, 7) = 25, BR(2, 8) = 32, and BR(2, 6) >= 19, with an Exact Integer Certificate for BR(2, 9) <= 37*. [waydelyle/bipartite-ramsey-br27-25-br28-32-lean4](https://github.com/waydelyle/bipartite-ramsey-br27-25-br28-32-lean4). [doi:10.5281/zenodo.25773527](https://doi.org/10.5281/zenodo.25773527).

## Verification

Run these commands from the release root with Lean 4.36.0 and Lake, Python 3.10 or later, Bash, a C++20 compiler and `shasum`. The default compiler is `clang++`. Set `CXX` to select another compiler. All proof and verification inputs are included.

```bash
set -e
shasum -a 256 -c SHA256SUMS.txt
(
  cd lean_production
  lake clean && LEAN_NUM_THREADS=2 lake build --no-ansi
  lake env leanchecker -v --fresh Pass2Main
  lake env lean Pass2Main.lean
)
(
  cd br26_le20_suite
  python3 -B verifier.py selftest --audit-dir ../data
  python3 -B verifier.py witness ../data/w9_33.txt --a 9 --b 9
  bash verify_br26_le20.sh
  python3 -B verify_independent.py
)
python3 -B scripts/check_baselines.py
python3 -B scripts/count_profiles.py
```

Expect nine axiom listings in [Pass2Main.lean](lean_production/Pass2Main.lean), each limited to `propext`, `Classical.choice` and `Quot.sound`. The two order-20 statements retain their hypothesis. The verifier accepts six positive controls and rejects 14 negative controls. On large witnesses `max_common_blue = -1` means the verifier proved avoidance by pruning without computing the exact maximum. The independent replay also checks two satisfiable controls.

## Files and regeneration

- [lean_production](lean_production/) contains 20 Lean modules with no external packages. [Ramsey.lean](lean_production/Ramsey.lean) defines the coloring and selection conventions.
- [data](data/) contains the Lean witnesses `best18_79.txt` and `w9_33.txt`, the alternative `w6_18.txt`, and the earlier controls `cyclic24.txt` and `cyclic31.txt`. **`negative_best18_78.txt` is deliberately invalid** and contains a blue 6 by 6. The JSON files contain two integer certificates and two degree-profile datasets.
- [br26_le20_suite](br26_le20_suite/) contains the six-target certificate, verifier, four C++ sources, replay scripts and [original strategies log](br26_le20_suite/verify.log) and [independent log](br26_le20_suite/indep_verify.log).
- [scripts](scripts/) contains the Lean table generator, baseline calculation and profile recount. To compare all ten generated files without changing the production tree, run the following subshell.

```bash
(
  set -e
  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  python3 -B scripts/gen_br29_cert.py --input data/compact.json --output-dir "$out"
  for file in "$out"/*.lean
  do
    cmp "$file" "lean_production/$(basename "$file")"
  done
)
```

[Figure source](figures/make_figure.py) writes the SVG and PNG beside itself. Run `python3 -B figures/make_figure.py` on macOS with Quick Look or with `rsvg-convert` installed. Raster output may vary with fonts and renderer. Check the distributed [manifest](SHA256SUMS.txt) before regenerating the image.

Released under the [MIT License](LICENSE).
