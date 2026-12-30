# Lean bounds for BR(2,6) and BR(2,9) with computer-assisted BR(2,6) <= 20 conditional in Lean on (18,13,4,6) UNSAT

Wayde Lyle, Independent (Isle of Man), ORCID 0009-0002-3379-4540

## Abstract

We prove `BR(2,6) <= 21` in Lean 4.36.0 and obtain the **computer-assisted upper bound `BR(2,6) <= 20`**. The latter is conditional inside Lean on `(18,13,4,6)` UNSAT. Lean reduces the square problem to this single rectangle, which we exclude outside Lean by exact integer verification and exhaustive C++20 search. With the earlier lower bound of 19 this gives `[19, 21]` unconditionally in Lean and `[19, 20]` with the external computation. Both arguments use no matrix search in the square endgame, with a kernel-checked finite derangement lemma.

We also give pure Lean 4.36.0 formalizations of both **earlier** numerical bounds `34 <= BR(2,9) <= 37`. The lower bound comes from P1 and the upper bound from P2. Neither parameter is determined exactly here.

## 1. Introduction and attribution

Let `BR(2,t)` be the least positive `N` for which every red/blue coloring of the edges of the complete bipartite graph `K_{N,N}` contains a red `K_{2,2}` or a blue `K_{t,t}`. In the matrix convention of [Ramsey.lean](lean_production/Ramsey.lean), true means red and false means blue. A valid `(m,n,a,b)` matrix has `m` rows and `n` columns, avoids red 2 by 2 rectangles and avoids blue rectangles on `a` distinct rows and `b` distinct columns. UNSAT means that no such matrix exists. Restricting an avoiding square to a smaller square preserves avoidance.

Pass 2 continues two releases by the same author. We use “Alert #66” as a short label for P2.

- **P1**. Wayde Lyle (2026-12-29). *Exact Determination of the Bipartite Ramsey Number BR(2, 8) = 32 and Unconditional Tighter Bounds on BR(2, 6) through BR(2, 10)*. [waydelyle/bipartite-ramsey-br28-exact-32](https://github.com/waydelyle/bipartite-ramsey-br28-exact-32). [doi:10.5281/zenodo.25770140](https://doi.org/10.5281/zenodo.25770140).
- **P2 (Alert #66)**. Wayde Lyle (2026-12-30). *Kernel-Checked Lean 4.36.0 Proofs of BR(2, 7) = 25, BR(2, 8) = 32, and BR(2, 6) >= 19, with an Exact Integer Certificate for BR(2, 9) <= 37*. [waydelyle/bipartite-ramsey-br27-25-br28-32-lean4](https://github.com/waydelyle/bipartite-ramsey-br27-25-br28-32-lean4). [doi:10.5281/zenodo.25773527](https://doi.org/10.5281/zenodo.25773527).

### 1.1 Earlier results and Pass 2 contributions

| Result | P1 | P2 (Alert #66) | Pass 2 | Contribution here |
|---|---|---|---|---|
| BR(2,6) lower bound | 18 | 19 in Lean | 19 in Lean | Reused witness proof |
| BR(2,6) upper bound | 22, exact integer certificate | 22 inherited | 21 in Lean | Stronger bound |
| BR(2,6) <= 20 | No | No | Lean implication plus exhaustive C++ | Computer-assisted improvement |
| BR(2,7) | [25, 26] | 25 in Lean | No export | Context only |
| BR(2,8) | 32 outside Lean | 32 in Lean | No export | Context only |
| BR(2,9) lower bound | 34, witness | 34 inherited | 34 in Lean | Formalization only |
| BR(2,9) upper bound | 38 | 37, exact integer certificate | 37 in Lean | Formalization only |

In particular, the earlier interval `[19, 22]` combined a Lean lower bound from P2 with an exact integer upper certificate **outside Lean** from P1. The Lean theorems for BR(2,7) and BR(2,8) belong to [P2's export module](https://github.com/waydelyle/bipartite-ramsey-br27-25-br28-32-lean4/blob/main/lean/Lab22Main.lean). Prior diagonal Lean work includes Fujimoto [F] and the Google DeepMind library [L].

### 1.2 Literature baselines

| Parameter | Literature baseline | Source of the endpoints | Pass 2 unconditional Lean | Combined result or earlier closure |
|---|---|---|---|---|
| BR(2,5) | 17 | Collins et al. [C], Theorem 6 | No export | Context only |
| BR(2,6) | [18, 24] | [A] and Kumar [K], Table 4.1 | [19, 21] | [19, 20] |
| BR(2,7) | [25, 35] | [S] and the method of [G] | No export | 25 in P2 (Alert #66) |
| BR(2,8) | [32, 44] | [U], [E], [H] and the method of [G] | No export | 32 in P2 (Alert #66) |
| BR(2,9) | [33, 54] | One-vertex padding per side and the method of [G] | [34, 37] | [34, 37] |

These are historical comparison intervals. Goddard, Henning and Oellermann [G] give `BR(2,6) <= 25` in Tables 1 and 2 of the author-hosted paper. The tables stop at `t = 6`. Kumar's 2024 BSc thesis [K] improves this to 24 using `127 + 448 = 575 < 576`. The upper endpoints 35, 44 and 54 are the benchmarks recorded in P1 and P2. They follow by applying Theorem 2 of [G] at the respective orders. We make no claim that the authors tabulated them or that they are optimal for that method.

The [baseline calculation](scripts/check_baselines.py) alternates the two sides after each step. For every set of `a` vertices with `d` common neighbors, the contributions to the counts of `K_{a,b}` and `K_{a,c}` are `C(d,b)` and `C(d,c)`. Theorem 2 interpolates between consecutive degrees and we round the resulting lower bound up. Starting with the edge count we grow through `(1,2), (2,3), ... , (t-1,t), (t,t)`. A positive result forces the desired rectangle. The red and blue caps thus obtained sum to `221 + 963 < 35^2`, `311 + 1552 < 44^2` and `420 + 2373 < 54^2`.

The incidence-free number of `PG(2,5)` is 7 [U, E, H]. Its 31 by 31 incidence matrix avoids blue 8 by 8, giving the lower endpoint 32 at `t = 8`. Padding with one new row and one new column of zeros preserves red avoidance. A blue 9 by 9 would contain an old blue 8 by 8, so the padded witness gives 33 at `t = 9`.

**Literature caveat.** The full text of Collins's 2015 RIT MS thesis [T] could not be accessed because of an automated bot challenge. Its coverage may include another bound for BR(2,6). The historical comparison and any priority assessment therefore remain provisional. This gap does not affect the proofs below.

![Bounds by source and final inequality at order 37](figures/pass2_bipartite_ramsey_summary.png)

*Figure 1.* The upper panel separates P1 and P2 from the Pass 2 Lean results and the stronger computer-assisted result. The lower panel shows why the edge bound at order 37 matters. The gap is 2 at `k = 17` and becomes negative at the excluded value `k = 18`.

## 2. Proofs

### 2.1 Integer bounds and their formalization

Write `L(m,n,a,b) >= w` when every valid rectangle has at least `w` red edges. The value 10000 exceeds the area of every rectangle considered and signals impossibility. A cap bounds the number of red edges using only red rectangle avoidance. For a vertex of degree `d`, deleting it and its red neighborhood removes the sum of its neighbors' degrees. This loss is at most `d + m - 1` for a row, since each other row meets its neighborhood at most once. The remaining rectangle avoids blue `(a-1)` by `b`. Bounds on smaller rectangles thus constrain possible losses at each degree. Summing row losses counts each column degree squared.

P2 already used coupled-flow certificates. Pass 2 adds packed tables and a strong-induction checker in [FlowDual.lean](lean_production/FlowDual.lean). The checker uses degree bounds, averaging, dynamic programming and integer Farkas multipliers for constraints on degree-class populations and edge counts. The multipliers show that nonnegative counts would give a nonnegative left side bounded above by a negative integer. All arithmetic is exact.

[BR29Tables.lean](lean_production/BR29Tables.lean) stores 703 cap entries in 12-bit slots and lower bounds in 14-bit slots indexed by `38m + n` within each table. Modules `BR29Check2` through `BR29Check9` check coverage by clearing verified slots. [BR29Cert.lean](lean_production/BR29Cert.lean) combines them by induction on `m + n`. The Lean dependency set contains 4,518 claims, with 297 Farkas checks and 27 dynamic-programming steps. The [generator](scripts/gen_br29_cert.py) selects these claims from the 4,529 entries in [compact.json](data/compact.json). The separate [full certificate](data/cert.json) contains 14,038 claims and 485 duals.

### 2.2 The two BR(2,6) witnesses

[BR26Lower.lean](lean_production/BR26Lower.lean) reuses P2's 79-edge [18 by 18 witness](data/best18_79.txt). Each pair of red row supports intersects in at most one column. Intersecting blue masks over six rows gives at most five common blue columns. This proves `BR(2,6) >= 19`. The [78-edge alternative](data/w6_18.txt) also works. The [negative control](data/negative_best18_78.txt) contains a blue 6 by 6 and must be rejected.

### 2.3 The unconditional upper bound 21

[BR26Upper21.lean](lean_production/BR26Upper21.lean) extracts the exclusions `(20,18,5,6)` and `(19,14,4,6)` and the bound `L(20,17,5,6) >= 83` from the Lean tables. In a putative 21 by 21 counterexample the first exclusion forces minimum degree four. The second forces disjoint neighborhoods for degree-four vertices on either side. Each vertex therefore sees at most one low (degree-four) vertex. The loss bounds give `5d - 1 <= d + 20`, so all other vertices have degree five.

With `e` red edges there are `k = 105 - e` low vertices per side. A low vertex loses at least 19 edges and leaves at least 83. Thus `k <= 3`, and at equality each low vertex has a low neighbor. Call a high vertex perfect if all its neighbors are high. At most nine high vertices on either side are imperfect, since there are at most eight low-to-high incidences when `k <= 2` and nine when `k = 3`. Perfect rows send at least 45 edges to high columns. Imperfect high columns can receive at most 36 of them, so some edge has two perfect endpoints.

The four other neighbors of each endpoint partition the opposite 16 remaining vertices into four groups of four. The resulting blocks are partial permutations by red rectangle avoidance. One row group has no low vertex and another has at most one. At least three column groups therefore give full permutations for both groups. These induce three pointwise distinct bijections between the two row groups. Two have the same sign, so their relative permutation is an even derangement on four letters and swaps two disjoint pairs. A swapped pair and its image meet only two columns in each of the two corresponding column groups. The four untouched columns, the four rows just chosen and the two unused spokes on each side give a blue 6 by 6.

In Lean the proof normalizes one bijection to the identity. The lemma `derangements` uses `decide +kernel` on the two remaining four-letter permutations. Orders 20 and 21 both use this finite check.

### 2.4 The computer-assisted upper bound 20

[BR26Upper20Square.lean](lean_production/BR26Upper20Square.lean) proves the square argument conditional on `∀ M, ¬ IsValidMatrix 18 13 4 6 M`. The Lean table excludes `(19,18,5,6)`, giving minimum degree three. The external premise forces any two vertices on one side to cover at least eight neighbors. Thus each vertex sees at most one neighbor of degree at most four. Now `3 + 5(d - 1) <= d + 19` forces maximum degree five. A degree-three vertex would share a neighbor with another vertex of degree at most five, giving union at most seven. Hence all degrees are four or five.

Each high vertex needs exactly one low neighbor since `25 > 24`. Counting the `k` low vertices per side gives `20 - k <= 4k <= 20`. For `k = 4` the four groups of four high vertices on each side form full permutation blocks and the previous derangement argument applies. For `k = 5` the low vertices form a perfect matching. The five groups of three high vertices on each side have empty diagonal blocks and permutation blocks off the diagonal. Three disjoint matchings between two column groups force the missing pair that completes a blue 6 by 6. The [detailed proof](br26_le20_suite/PROOF20.md) gives the precise row and column choices.

The [standalone verifier](br26_le20_suite/verifier.py) checks six targets in [rect20.json](br26_le20_suite/rect20.json), using 156 claims and five integer duals. They restrict the rectangle to 59, 60 or 61 red edges. In support notation every pair of rows must intersect in at most one label and every four rows must cover at least eight of the 13 labels. Three profiles have a size-two row and eleven have none.

**Exhaustive C++20 enumeration excludes all 14 profiles.** One strategy splits the cases between `two.cpp` and `triples.cpp`. A second uses `rect.cpp` in decreasing size order. The two strategies share column pruning code. A separately written [independent verifier](br26_le20_suite/indep_verify.cpp) tracks explicit column equivalence classes and checks the same 14 profiles. The decreasing-size search also tests extra profiles that the size-two reduction already rules out. The [two-strategy log](br26_le20_suite/verify.log) and [independent log](br26_le20_suite/indep_verify.log) record these runs. Earlier SAT cross-checks covered only **3 of 14** profiles, namely `(0,8,9,1)`, `(0,7,10,1)` and `(3,1,14,0)` in order of decreasing row size 5 through 2. SAT material is outside this archive and the proof does not depend on it.

### 2.5 Formalizing the lower bound 34

The [33 by 33 matrix](data/w9_33.txt) is byte-identical to [P1's witness](https://github.com/waydelyle/bipartite-ramsey-br28-exact-32/blob/main/witnesses/w9_33.txt). Its two diagonal blocks are the incidence matrix of `PG(2,5)`, with difference set `{0,1,3,8,12,18}` modulo 31, and `[[1,1],[1,0]]`. All other entries are zero. The blocks contribute 186 and three red edges, respectively, and neither admits a red rectangle.

Index rows and columns from zero. If row 31 belongs to a blue 9 by 9, both new columns are excluded. At least seven old rows then miss nine old columns. The analogous case for column 31 follows by transposition and negation modulo 31. If neither index 31 occurs, removing index 32 on either side leaves at least eight old rows and eight old columns. [BR29Lower34.lean](lean_production/BR29Lower34.lean) rules out both outcomes by checking incidence-preserving permutations and seven layers of extensions. Each of 22 seven-row representatives has at most eight common blue columns. Every extension by an eighth distinct row has fewer than eight. This last extension check is needed for the 8 by 8 case.

### 2.6 Formalizing the upper bound 37

[BR29Terminal.lean](lean_production/BR29Terminal.lean) and [BR29Main.lean](lean_production/BR29Main.lean) use the exclusion of `(36,32,8,9)`, the bound `L(36,31,8,9) >= 198` and the cap of 239 red edges at order 37. In a counterexample, deleting a vertex of degree at most five and its neighbors would leave the forbidden rectangle. Thus `6d <= loss <= d + 36`, so every degree is six or seven. Each side has `k` vertices of degree seven and `e = 222 + k <= 239`.

Each degree-six row loses at most `e - 198 = 24 + k` edges. A degree-seven row loses at most 43. The exact column square sum exceeds the resulting upper bound on total row loss by

`36(37 - k) + 49k - (37 - k)(24 + k) - 43k = k^2 - 43k + 444`.

This is at least two for `0 <= k <= 17`, contradicting the loss identity. At `k = 18` the difference would be -6. The cap excludes that case.

## 3. Remaining orders

At `N = 19` for BR(2,6), the [saved relaxation](data/class19.json) contains 132 unordered degree-profile pairs over 76..88 edges. These data alone cannot decide whether a coloring exists.

Orders 34, 35 and 36 remain unresolved here for BR(2,9). Let `z(n;2)` denote the largest number of red edges in a red-rectangle-free `n` by `n` matrix. Gan [J] reports `z(34;2) = 204` and `z(35;2) = 213`. Davies [D] proves `z(36;2) <= 223`. An earlier internal script returned an upper bound of 224. That calculation is superseded and is neither a Lean export nor a premise of our proofs.

At order 36 the full certificate excludes `(35,32,8,9)` and `(34,27,7,9)` and gives `L(35,31,8,9) >= 189`. The first forces minimum degree five. The second makes degree-five neighborhoods disjoint on each side. Thus `6d - 1 <= d + 35` forces maximum degree seven. Any degree-five vertex loses at least 29, giving at least 218 edges. Otherwise all degrees are at least six, giving at least 216 edges. Using Davies's bound leaves **216..223 edges and 106 unordered degree-profile pairs** in the [saved relaxation](data/class36.json).

| Edges | 216 | 217 | 218 | 219 | 220 | 221 | 222 | 223 | Total |
|---|---|---|---|---|---|---|---|---|---|
| Pairs | 1 | 1 | 4 | 26 | 30 | 23 | 14 | 7 | 106 |

The [recount](scripts/count_profiles.py) checks degree totals and class incidence margins, identifies a pair with its transpose and filters out the one stored record at 224 edges. It counts the archived data without regenerating the relaxation or asserting graph existence. These exploratory counts and the external Zarankiewicz results play no role in the Lean bounds.

## 4. Theorem exports and reproduction

[Pass2Main.lean](lean_production/Pass2Main.lean) exports the following statements. Each `_fin` variant uses finite index types for the square. Both order-20 forms take the same rectangle hypothesis.

| Export | Meaning | Finite variant |
|---|---|---|
| `main_br_2_6_ge_19` | `BipartiteRamseyGe 6 19` | None |
| `main_br_2_6_le_21` | `BipartiteRamseyLe 6 21` | `main_br_2_6_le_21_fin` |
| `main_br_2_6_le_20_of_rect1813` | `BipartiteRamseyLe 6 20` assuming the exclusion | `main_br_2_6_le_20_of_rect1813_fin` |
| `main_br_2_9_ge_34` | `BipartiteRamseyGe 9 34` | `main_br_2_9_ge_34_fin` |
| `main_br_2_9_le_37` | `BipartiteRamseyLe 9 37` | `main_br_2_9_le_37_fin` |

The project uses only Init and Std. All nine axiom reports list `[propext, Classical.choice, Quot.sound]`. A hypothesis is an argument, so its absence from an axiom list does not discharge it.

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

See the [README](README.md) for deterministic regeneration of the Lean tables and instructions for rendering Figure 1.

## References

- **P1**. Wayde Lyle (2026-12-29). *Exact Determination of the Bipartite Ramsey Number BR(2, 8) = 32 and Unconditional Tighter Bounds on BR(2, 6) through BR(2, 10)*. [waydelyle/bipartite-ramsey-br28-exact-32](https://github.com/waydelyle/bipartite-ramsey-br28-exact-32). [doi:10.5281/zenodo.25770140](https://doi.org/10.5281/zenodo.25770140).
- **P2 (Alert #66)**. Wayde Lyle (2026-12-30). *Kernel-Checked Lean 4.36.0 Proofs of BR(2, 7) = 25, BR(2, 8) = 32, and BR(2, 6) >= 19, with an Exact Integer Certificate for BR(2, 9) <= 37*. [waydelyle/bipartite-ramsey-br27-25-br28-32-lean4](https://github.com/waydelyle/bipartite-ramsey-br27-25-br28-32-lean4). [doi:10.5281/zenodo.25773527](https://doi.org/10.5281/zenodo.25773527).
- **[A]** Nitiphoom Adsawatithisakul, Waraporn Summart and Decha Samana. [Lower Bounds of Some Small Bipartite Ramsey Numbers br(K2,2;Kn,n)](https://li01.tci-thaijo.org/index.php/cast/article/view/122448). *Current Applied Science and Technology* 17(2), 2017 issue, online 2018.
- **[C]** Alex F. Collins, Alexander W. N. Riasanovsky, John C. Wallace and Stanislaw P. Radziszowski. *Zarankiewicz Numbers and Bipartite Ramsey Numbers*. [arXiv:1604.01257](https://arxiv.org/abs/1604.01257), 2016, Theorem 6.
- **[D]** Jason Davies. [A local obstruction at order six](https://github.com/jasondavies/zarankiewicz-ramsey/blob/main/paper/order-six.pdf). Repository note, opening proposition. [Source](https://github.com/jasondavies/zarankiewicz-ramsey/blob/main/paper/order-six.tex).
- **[E]** Andrew Elvey Price, Muhammad Adib Surani and Sanming Zhou. *The Isoperimetric Number of the Incidence Graph of PG(n,q)*. *The Electronic Journal of Combinatorics* 25(3), 2018. [doi:10.37236/6980](https://doi.org/10.37236/6980).
- **[F]** Nobuki Fujimoto. [Lean 4 formalization of b(2,2) = 5](https://doi.org/10.5281/zenodo.19700858). Zenodo, 2026. DOI `10.5281/zenodo.19700858`.
- **[G]** Wayne Goddard, Michael A. Henning and Ortrud R. Oellermann. *Bipartite Ramsey numbers and Zarankiewicz numbers*. *Discrete Mathematics* 219 (2000), 85-95. [doi:10.1016/S0012-365X(99)00370-2](https://doi.org/10.1016/S0012-365X%2899%2900370-2). [Author copy](https://people.computing.clemson.edu/~goddard/papers/bipartiteRamsey.pdf).
- **[H]** Philipp Heering, Klaus Metsch, Vladislav Taranchuk and Zsuzsa Weiner. *A note on the chromatic number of Kneser graphs on chambers of projective planes and incidence-free sets*. [arXiv:2605.12030](https://arxiv.org/abs/2605.12030), 2026, Table 1 and Section 4.
- **[J]** Junwei Gan. *Two exact Zarankiewicz numbers for rectangle-free squares of orders 34 and 35*. [Hexagon 2612.11180](https://hexagonmath.org/abs/2612.11180), 2026-12-29.
- **[K]** Yogesh Kumar. [Zarankiewicz Numbers and Bipartite Ramsey Numbers](https://github.com/yogesh2kk/thesis_project/blob/main/thesis_YogeshKumar.pdf). BSc thesis, Budapest University of Technology and Economics, 2024. Supervisor Tamás Héger. Table 4.1.
- **[L]** Google DeepMind. [Diagonal Bipartite Ramsey Numbers and Thomason's Theorem](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/BipartiteRamsey.lean). Lean module in `formal-papers`.
- **[S]** Decha Samana and Peerasak Intarapaiboon. [An Improved Lower Bound for Bipartite Ramsey Numbers br(2,7) and br(2,8)](https://www.iaeng.org/publication/IMECS2017/IMECS2017_pp976-978.pdf). *Proceedings of the International MultiConference of Engineers and Computer Scientists*, vol. II, 2017, 976-978, Theorem II.1.
- **[T]** A. F. Collins. [Bipartite Ramsey Numbers and Zarankiewicz Numbers](https://repository.rit.edu/theses/8626/). MS thesis, Rochester Institute of Technology, 2015. Bibliographic details follow reference 5 of [C]. Full text unexamined.
- **[U]** Patricia K. Ure. *A study of (0,n,n+1)-sets and other solutions of the isoperimetric problem in finite projective planes*. PhD thesis, California Institute of Technology, 1996. [doi:10.7907/jkr3-f689](https://doi.org/10.7907/jkr3-f689).
