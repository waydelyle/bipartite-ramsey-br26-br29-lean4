// Separately written verifier for (m, n, 4, b) bipartite Ramsey matrices.
// Conditions checked unconditionally for every row subset:
//   1. Red K_{2,2}-free: for all i < j, |R[i] cap R[j]| <= 1.
//   2. Blue K_{4,b}-free: for all i < j < k < l, |R[i] cup R[j] cup R[k] cup R[l]| >= n - b + 1.
//
// Symmetry breaking:
//   - Rows of the same degree form a contiguous block; masks within each block are strictly
//     increasing as unsigned integers.
//   - Columns are partitioned into equivalence classes (identical incidence vector on rows 0..h-1),
//     stored explicitly in the first n entries of the Cls array.
//   - Within each equivalence class, a candidate row mask x is canonical iff for every pair
//     c1 < c2 in the same class, we never have bit c1 == 0 and bit c2 == 1.

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

struct Solver {
    int m = 18;
    int n = 13;
    int min_union = 8;
    bool use_sym = true;
    bool require_first_row_res3 = false;
    vector<int> degs;
    array<uint32_t, 24> chosen{};
    vector<vector<uint32_t>> by_deg;
    uint64_t nodes = 0;
    bool found = false;
    vector<uint32_t> witness;

    using Cls = array<uint8_t, 16>;

    inline bool is_canonical(uint32_t x, const Cls& cls) const {
        if (!use_sym) return true;
        uint32_t seen_zero = 0;
        for (int c = 0; c < n; ++c) {
            uint8_t g = cls[c];
            if ((x >> c) & 1u) {
                if ((seen_zero >> g) & 1u) return false;
            } else {
                seen_zero |= (1u << g);
            }
        }
        return true;
    }

    inline Cls refine_classes(const Cls& cls, uint32_t x) const {
        Cls next{};
        // Map (old_group, bit) -> new_group_id in 0..n-1
        int8_t map_id[32];
        for (int i = 0; i < 32; ++i) map_id[i] = -1;
        uint8_t nxt_id = 0;
        for (int c = 0; c < n; ++c) {
            int key = (cls[c] << 1) | ((x >> c) & 1u);
            if (map_id[key] < 0) map_id[key] = nxt_id++;
            next[c] = (uint8_t)map_id[key];
        }
        return next;
    }

    inline bool ok_with_prefix_full(int h, uint32_t y) const {
        for (int i = 0; i <= h; ++i) {
            if (popcount(chosen[i] & y) > 1) return false;
        }
        for (int i = 2; i <= h; ++i) {
            uint32_t yi = y | chosen[i];
            for (int j = 1; j < i; ++j) {
                uint32_t yij = yi | chosen[j];
                if (popcount(yij) >= min_union) continue;
                for (int k = 0; k < j; ++k) {
                    if (popcount(yij | chosen[k]) < min_union) return false;
                }
            }
        }
        return true;
    }

    inline bool ok_with_last(int h, uint32_t y) const {
        uint32_t x = chosen[h];
        if (popcount(x & y) > 1) return false;
        uint32_t xy = x | y;
        if (popcount(xy) >= min_union) return true;
        for (int i = 1; i < h; ++i) {
            uint32_t xyi = xy | chosen[i];
            if (popcount(xyi) >= min_union) continue;
            for (int j = 0; j < i; ++j) {
                if (popcount(xyi | chosen[j]) < min_union) return false;
            }
        }
        return true;
    }

    void dfs(int h, const Cls& cls, const vector<uint32_t>& cand) {
        if (found) return;
        nodes++;
        if (h == m) {
            for (int i = 0; i < m; ++i) {
                if (popcount(chosen[i]) != degs[i]) return;
                for (int j = i + 1; j < m; ++j) {
                    if (popcount(chosen[i] & chosen[j]) > 1) return;
                }
            }
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < m; ++j)
                    for (int k = j + 1; k < m; ++k)
                        for (int l = k + 1; l < m; ++l)
                            if (popcount(chosen[i] | chosen[j] | chosen[k] | chosen[l]) < min_union)
                                return;
            found = true;
            witness.assign(chosen.begin(), chosen.begin() + m);
            return;
        }

        int d = degs[h];
        int same = 1;
        while (h + same < m && degs[h + same] == d) same++;
        if ((int)cand.size() < same) return;

        int limit = (int)cand.size() - same;
        vector<uint32_t> next_cand;
        for (int idx = 0; idx <= limit; ++idx) {
            uint32_t x = cand[idx];
            if (!is_canonical(x, cls)) continue;
            chosen[h] = x;

            if (h + 1 == m) {
                dfs(m, cls, {});
                if (found) return;
                continue;
            }

            Cls next_cls = refine_classes(cls, x);
            next_cand.clear();
            if (same > 1) {
                next_cand.reserve(cand.size() - idx - 1);
                for (int j = idx + 1; j < (int)cand.size(); ++j) {
                    uint32_t y = cand[j];
                    if (ok_with_last(h, y)) next_cand.push_back(y);
                }
            } else {
                const auto& pool = by_deg[degs[h + 1]];
                next_cand.reserve(pool.size());
                for (uint32_t y : pool) {
                    if (require_first_row_res3 && popcount(y >> 2) != 3) continue;
                    if (ok_with_prefix_full(h, y)) next_cand.push_back(y);
                }
            }
            dfs(h + 1, next_cls, next_cand);
            if (found) return;
        }
    }

    bool solve() {
        by_deg.assign(n + 1, {});
        uint32_t total = 1u << n;
        for (uint32_t mask = 0; mask < total; ++mask) {
            int p = popcount(mask);
            if (p <= 6) by_deg[p].push_back(mask);
        }
        Cls init_cls{};
        for (int c = 0; c < n; ++c) init_cls[c] = 0;

        nodes = 0;
        found = false;
        witness.clear();

        if (require_first_row_res3) {
            if (degs[0] != 2) return false;
            chosen[0] = 3u;
            Cls cls1 = refine_classes(init_cls, 3u);
            vector<uint32_t> init_cand;
            for (uint32_t y : by_deg[degs[1]]) {
                if (popcount(y >> 2) == 3 && popcount(y & 3u) <= 1) {
                    init_cand.push_back(y);
                }
            }
            dfs(1, cls1, init_cand);
            return found;
        }

        dfs(0, init_cls, by_deg[degs[0]]);
        return found;
    }
};

int main(int argc, char** argv) {
    if (argc < 9) {
        cerr << "Usage: indep_verify m n min_union mode f5 f4 f3 f2 [nosym]\n";
        return 2;
    }
    Solver S;
    S.m = stoi(argv[1]);
    S.n = stoi(argv[2]);
    S.min_union = stoi(argv[3]);
    string mode = argv[4];
    int f5 = stoi(argv[5]), f4 = stoi(argv[6]), f3 = stoi(argv[7]), f2 = stoi(argv[8]);
    if (argc >= 10 && string(argv[9]) == "nosym") S.use_sym = false;

    if (f5 + f4 + f3 + f2 != S.m) {
        cerr << "Profile sum mismatch\n";
        return 2;
    }

    if (mode == "asc") {
        for (int i = 0; i < f2; ++i) S.degs.push_back(2);
        for (int i = 0; i < f3; ++i) S.degs.push_back(3);
        for (int i = 0; i < f4; ++i) S.degs.push_back(4);
        for (int i = 0; i < f5; ++i) S.degs.push_back(5);
    } else if (mode == "desc") {
        for (int i = 0; i < f5; ++i) S.degs.push_back(5);
        for (int i = 0; i < f4; ++i) S.degs.push_back(4);
        for (int i = 0; i < f3; ++i) S.degs.push_back(3);
        for (int i = 0; i < f2; ++i) S.degs.push_back(2);
    } else if (mode == "res3") {
        S.require_first_row_res3 = true;
        for (int i = 0; i < f2; ++i) S.degs.push_back(2);
        for (int i = 0; i < f4; ++i) S.degs.push_back(4);
        for (int i = 0; i < f3; ++i) S.degs.push_back(3);
        for (int i = 0; i < f5; ++i) S.degs.push_back(5);
    } else {
        cerr << "Unknown mode\n";
        return 2;
    }

    bool sat = S.solve();
    cout << (sat ? "SAT" : "UNSAT") << " nodes=" << S.nodes
         << " m=" << S.m << " n=" << S.n << " u=" << S.min_union
         << " mode=" << mode << " prof=(" << f5 << "," << f4 << "," << f3 << "," << f2 << ")\n";
    if (sat) {
        for (int i = 0; i < S.m; ++i) {
            for (int c = 0; c < S.n; ++c) cout << ((S.witness[i] >> c) & 1u);
            cout << "\n";
        }
    }
    return 0;
}
