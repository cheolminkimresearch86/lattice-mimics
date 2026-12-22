"""Paper I, Appendix A. Rational enclosures from the alternating vacancy sum for the numerical examples in Appendix A.

Run with Python 3.10 or newer and assertions enabled. Standard library only.
This calculation is independent of the proof of the analytic classification.
"""
from fractions import Fraction as F
from math import ceil, factorial, floor

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

N = 22
SCALE = 10**38
UNIT = F(1, SCALE)


def arctan_series(n):
    return sum(F((-1)**k, (2*k+1) * n**(2*k+1)) for k in range(42))


# Machin's formula. Bound the two alternating tails and nearest rounding.
PI = F(round((16*arctan_series(5) - 4*arctan_series(239))*10**55), 10**55)
assert 16*F(1, 85*5**85) + 4*F(1, 85*239**85) + F(1, 2*10**55) < F(1, 10**54)
assert 3 < PI < 4 and F(2**63, factorial(63)) < F(1, 10**54)


def complement_entry(a, d):
    if d == 0:
        return 1-a
    k = round(a*d)
    x = (a*d-k)*PI
    assert abs(x) < 2
    sine = sum((-1)**j * x**(2*j+1) / factorial(2*j+1) for j in range(31))
    return UNIT * round(-(-1)**k * sine / (PI*d*UNIT))


def schur_minors(row):
    """Solve by Toeplitz recursion and verify every exact normal equation."""
    coeff = []
    pivot = row[0]
    minors = [F(1), pivot]
    for j in range(1, len(row)):
        reflection = (row[j] - sum(coeff[k-1]*row[j-k] for k in range(1, j)))/pivot
        coeff = [x-reflection*y for x, y in zip(coeff, reversed(coeff))] + [reflection]
        pivot *= 1-reflection**2
        assert pivot > 0
        assert all(sum(coeff[i-1]*row[abs(i-k)] for i in range(1, j+1)) == row[k]
                   for k in range(1, j+1))
        assert pivot == row[0] - sum(coeff[k-1]*row[k] for k in range(1, j+1))
        minors.append(minors[-1]*pivot)
    return minors


def bareiss_minors(row):
    """Independent fraction-free integer elimination on the rounded matrix."""
    from math import lcm
    size = len(row)
    scale = lcm(*(x.denominator for x in row))
    data = [int(scale*x) for x in row]
    mat = [[data[abs(i-j)] for j in range(size)] for i in range(size)]
    previous, minors = 1, [F(1)]
    for k in range(size):
        pivot = mat[k][k]
        assert pivot > 0
        minors.append(F(pivot, scale**(k+1)))
        for i in range(k+1, size):
            for j in range(k+1, size):
                numerator = mat[i][j]*pivot - mat[i][k]*mat[k][j]
                mat[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
        previous = pivot
    return minors


def h_bounds(a):
    row = [complement_entry(a, i) for i in range(N)]
    values = schur_minors(row)
    assert values == bareiss_minors(row)
    # Telescoping the rows bounds the perturbation of every leading minor.
    err = N*UNIT
    delta = N*err*(1+err)**(N-1)

    # Consecutive partial sums bracket the probability of an odd vacancy run.
    def partial(k):
        return sum((-1)**(j-1)*values[j] for j in range(1, k+1))
    assert N % 2 == 0
    lo = partial(N) - N*delta
    hi = partial(N-1) + (N-1)*delta
    assert (1-a)/2 < lo <= hi < min(F(1,2),1-a)
    return lo, hi


def bracket(lo, hi):
    return floor(lo*10**24), ceil(hi*10**24)


def main():
    for number, sign in [('0.3999384135154356', -1), ('0.3999384135154357', 1), ('0.4', 1)]:
        a = F(number)
        lo, hi = h_bounds(a)
        lo, hi = 2*(a-hi), 2*(a-lo)
        assert min(lo*sign, hi*sign) > 0
        print('a =', number, '  10^24 (rho+2a-1) enclosed by', bracket(lo, hi))
    lo, hi = h_bounds(F(1, 3))
    lo, hi = 3*lo, 3*hi
    assert F('1.2499783033847945') < lo <= hi < F('1.2499783033847946')
    print('10^24 B_crit(1/3) enclosed by', bracket(lo, hi))
    print('PASS. All 22 leading minors agree by both methods at each of four inputs.')


if __name__ == '__main__':
    main()
