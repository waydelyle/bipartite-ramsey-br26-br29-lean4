# Computer-assisted BR(2,6) <= 20, conditional in Lean on (18,13,4,6) UNSAT

The proof has a finite rectangle check and an elementary square argument. All orders refer to rows first. Red neighbors are ones. In a counterexample, deleting r rows and their combined red neighborhood gives a smaller counterexample with first blue parameter reduced by r. Further restriction of columns preserves avoidance.

## Verified inputs

The [integer verifier](verifier.py) checks the following six targets in [rect20.json](rect20.json). See the [replay log](verify.log). The 156 claims use 5 integer Farkas duals. No improved Zarankiewicz cap is assumed.

* (19,18,5,6), (17,12,3,6) and (16,9,2,6) are impossible.
* (18,13,4,6) has at least 59 edges and (17,13,4,6) at least 55.
* (17,11,3,6) has at least 51 edges. The ordinary cap is 51 by averaging from cap(17,10) = 47. The verifier computes the cap by integer recurrence.

## Exhausting (18,13,4,6)

Represent the 18 rows as subsets of 13 labels. Any two intersect in at most one label. Any four have union size at least 8. The edge count e belongs to 59..61 by the verified lower bound and ordinary cap(18,13) = 61. Each size is at least 2 by (17,12,3,6), at most e-55 by deleting the row alone. A size 6 at e = 61 is also impossible by the degree band. Indeed deleting the row and its six columns leaves at most cap(17,7) = 36 edges, and at least 61-(6+17). The latter is 38, a contradiction.

If a size 2 occurs, remove that row and its two columns. The remaining rows have size at least 3 by (16,9,2,6) and total size at most 51 by cap(17,11). They are all triples. Restoring the columns can add one member per row at most. Thus exactly e-53 of those rows have size 4, each using one of the two labels. The others are triples disjoint from the two labels. The program two.cpp fixes the first row to labels 0 and 1, then enumerates these families. For 6, 7 and 8 size-4 rows respectively it visits 11840661, 480 and 480 nodes with zero solutions.

Otherwise there are f size-5 rows, q = e-54-2f size-4 rows and t = 18-q-f triples. This gives 11 cases for e in 59..61, f from 0 to floor((e-54)/2). In triples.cpp fix a label of maximum triple multiplicity d. Then ceil(3t/13) <= d <= 6, and the d triples containing that label have disjoint remaining pairs, so can be fixed as {0,1,2}, {0,3,4}, etc. Enumerate the remaining triples, then size-4 and size-5 rows. Enforce the maximum multiplicity among triples. For every new candidate test intersections and the union condition with three earlier rows. The union test is automatic unless the four rows are all triples or three are triples with one size-4 row. Indeed the union is at least the sum of sizes minus six. All cases yield zero solutions.

Both searches use increasing integer masks within each free equal-size family. At any prefix, adjacent columns still indistinguishable on all fixed rows may only be selected in initial segments, lower bits first. To justify this, take the lexicographically least sequence of remaining masks over column permutations preserving the initial fixed rows and row sorting within free families. Swapping a later selected bit with an earlier unselected one in an indistinguishable pair leaves the prefix unchanged and decreases the current mask. Resorting the family cannot increase the resulting sequence. This contradicts minimality. Each added row splits the cells along its bit transitions. A candidate list filtered by the prefix may be inherited when the size is unchanged, checking only new constraints involving the last added row. At a size change the complete new list is filtered against the entire prefix.

For a separate cross-check rect.cpp uses decreasing sizes and no distinguished label or maximum-triple-degree condition. Its direct four-row union test runs only when the current row has `size <= 4`. Rows are added in nonincreasing order. If the fourth row itself has size 5, all four have size 5, so their union has size at least 20 - 6 = 14 by the pairwise intersection bound. More precisely, the code filters a candidate for the *next* row. Even at a transition from size 5 to a smaller candidate, the three earlier rows all have size 5, giving at least 15 + 2 - 6 = 11. No skipped test can reject a candidate. The search only needs f <= 3 because a size-2 row precludes any size-5 row by the triples argument above, and otherwise 2f <= e - 54 <= 7. The pair budget is 78 since each of the 13 choose 2 label pairs can occur at most once.

The two strategies share pruning code in `triples.cpp` and `rect.cpp`. The separately written [indep_verify.cpp](indep_verify.cpp) keeps explicit column equivalence classes. It tests intersections and four-row unions against the prefix, then rechecks the completed matrix if it reaches a leaf. It uses decreasing row sizes for the 11 profiles without a pair. For the other three it fixes the pair first and requires each remaining row to have exactly three labels outside it. The same minimality argument applies to permutations within each equivalence class.

From this directory run `bash verify_br26_le20.sh` for the six integer checks and both original strategies. Run `python3 -B verify_independent.py` for the [separate replay](indep_verify.log). This verifies two satisfiable controls with minimum union seven before requiring UNSAT on all 14 profiles with minimum union eight. The tuple in each log line of that replay lists the counts of rows of sizes 5, 4, 3 and 2 in that order. Both commands use Python 3.10 or later and a C++20 compiler (default `clang++`, override with `CXX`). The integer verifier alone does not exclude the rectangle.

## The square

Suppose a 20 x 20 counterexample exists. The first verified input forces minimum degree 3, by transposition on both sides. Any two vertices on the same side have at least eight neighbors in their union, by the exhausted rectangle. In particular every vertex has at most one neighbor of degree at most 4. The sum of neighbor degrees at a degree-d vertex is at least 3+5(d-1) and at most d+19 by distinct second neighbors. Thus d <= 5. A degree-3 vertex cannot share a neighbor with any other vertex on its side, impossible by minimum degree. All degrees are 4 or 5.

Call degree-4 vertices low and degree-5 vertices high. The number k of low vertices on each side is 100-e, where e now counts square edges. Every high vertex has exactly one low neighbor, since five high neighbors would have degree sum 25 > 24. The low vertices have disjoint neighborhoods on each side. Hence 20-k <= 4k <= 20, so k = 4 or 5.

### Four low vertices

There are no low-low edges. Each low column groups four high rows, and each low row groups four high columns. The core between high groups consists of 4 by 4 permutation blocks by C4-freeness and degree. For any two row groups, each column group induces a matching of their rows by a common neighbor. Among three such bijections two have equal sign, and their relative permutation is a fixed-point-free even permutation on four letters, hence two disjoint transpositions. A transposed pair and its common image give four high rows meeting just two columns in each of the two selected column groups. Take the four untouched columns. Add the two low columns for unused row groups and the two low rows for unused column groups. This is a blue 6 by 6.

### Five low vertices

The low-low edges are a perfect matching, indexed by 0..4. Each low column i groups three high rows R_i, and analogously the low rows group high columns C_i. Each diagonal block is empty by C4-freeness with the low matching. Every off-diagonal block is a permutation of order 3.

Choose a in R_0 and b in R_1 sharing a neighbor in C_2. Their respective neighbors in C_3 are distinct, as are those in C_4. Each of R_0,R_1,R_2 induces a perfect matching from C_3 to C_4 by its rows. These matchings are disjoint by C4-freeness, so partition all nine pairs. The remaining unused element of C_3 and the remaining unused element of C_4 form a pair in the R_2 matching. Indeed if it belonged to the R_0 matching, then together with the pair for a it would force the pair for b into that matching too. Likewise for R_1.

Take low rows 0 and 1, a and b, and the two rows of R_2 other than the one inducing that remaining pair. Take low columns 3 and 4, the two columns of C_2 other than the common neighbor, and the remaining pair in C_3 and C_4. All 36 entries are zero, a contradiction.

This proves the upper bound, conditional only on the reproducible integer and finite enumerations described above. The accompanying [BR26Upper20Square.lean](../lean_production/BR26Upper20Square.lean) proves the square implication in Lean with the (18,13,4,6) impossibility as its only explicit premise. Both orders 20 and 21 use no matrix search in the square endgame, with a kernel-checked finite derangement lemma. The finite searches establishing the rectangle premise run outside Lean.
