"""Apply Goddard, Henning and Oellermann's Theorem 2 to balanced hosts."""
from math import comb


def lift(n, a, b, c, e):
    # Each a-set has d common neighbors and contributes C(d,b) and C(d,c).
    # Interpolate between adjacent d, then round the lower bound up.
    if not e:
        return 0
    count = comb(n, a)
    d = next(j for j in range(b, n + 1) if count * comb(j, b) >= e)
    excess = e - count * comb(d - 1, b)
    step = comb(d - 1, b - 1)
    return count * comb(d - 1, c) + (excess * comb(d - 1, c - 1) + step - 1) // step


def forced(n, t, edges):
    previous = 1
    for a in range(1, t + 1):
        edges = lift(n, a, previous, min(t, a + 1), edges)
        previous = a
    return edges > 0


def cap(n, t):
    lo, hi = 0, n * n
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if forced(n, t, mid):
            hi = mid
        else:
            lo = mid
    return lo


if __name__ == "__main__":
    for t, n in [(5, 19), (6, 25), (7, 35), (8, 44), (9, 54)]:
        red, blue = cap(n, 2), cap(n, t)
        print(f"t={t} N={n} red={red} blue={blue} sum={red + blue} square={n*n}")
        if red + blue >= n*n:
            raise ValueError("Insufficient bound")
