"""Check the formulas for OEIS A250351 using only the Python standard library."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb, factorial, isqrt
from pathlib import Path
import json
import sys

from arrays import (Transfer, boundary_counts, count, evaluate, falling_coefficients,
                    partition_count, row, row_numerator)
from binaryproof import COEFFICIENTS, check_binary
from spectrum import check_strips


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def direct(n, k):
    choices = (range(i, i + k + 1) for i in range(n))
    return sum(max(Counter(w).values(), default=0) <= 2 for w in product(*choices))


def check_ramps():
    # Use each legal boundary label or leave a hole. At width n-2 there
    # are no common labels, and the two ramps have disjoint label sets.
    for n in range(8):
        choices = [(*range(i, i + n - 1), None) for i in range(n)]
        counts = [0] * (n + 1)
        for word in product(*choices):
            used = Counter(word)
            holes = used.pop(None, 0)
            if max(used.values(), default=0) <= 2:
                counts[holes] += 1
        check(tuple(counts) == boundary_counts(n), f"boundary counts at n={n}")

        # Count j disjoint pairs by ordering their 2j positions, forgetting
        # the orientation of each pair and the order of the pairs.
        falling = [0] * (n + 1)
        for a, weight in enumerate(counts):
            for j in range(a // 2 + 1):
                pairs = factorial(a) // (factorial(a - 2*j) * 2**j * factorial(j))
                falling[a - j] += weight * pairs
        check(tuple(falling) == falling_coefficients(n), f"falling coefficients at n={n}")

    # Only one triple at a time can contribute in degree n-2.
    n = 80
    check(row(n)[-3:] == (comb(n, 2) - comb(n, 3), n, 1), "leading terms at n=80")
    print("Both boundary counts and falling coefficients agree with direct enumeration.")


def check_entries():
    for k in range(10):
        for n, term in enumerate(Transfer(k).terms(11)):
            label = f"T({n},{k})"
            check(term == partition_count(n, k), f"partition mismatch at {label}")
            check(term == count(n, k), f"count mismatch at {label}")
            if (k + 1) ** n <= 50_000:
                check(direct(n, k) == term, f"direct enumeration mismatch at {label}")
            if k >= n - 2:
                check(evaluate(row(n), k) == term, f"polynomial mismatch at {label}")
    print("Partition and subset counts agree for 0 <= n <= 10, 0 <= k <= 9.")

    # Compare two degree-n polynomials at n+1 widths. Also check the first
    # width below the cutoff, where using just the polynomial would overcount.
    for n in range(11):
        coefficients = row(n)
        check(len(coefficients) == n + 1 and coefficients[-1] == 1, f"degree at n={n}")
        for k in range(n, 2 * n + 1):
            check(partition_count(n, k) == evaluate(coefficients, k), f"row n={n}, k={k}")
    for n in range(3, 16):
        k = n - 3
        actual = list(Transfer(k).terms(n + 1))[-1]
        check(actual == count(n, k) < evaluate(row(n), k), f"cutoff at n={n}")
    print("Polynomial algorithm and sharp cutoff checks passed.")


def check_row_series():
    # Coefficients for positive widths, beginning with a zero constant term.
    barker = {
        3: (0, 8, -6, 6, -2),
        4: (0, 16, -5, 20, -4, -4, 1),
        5: (0, 32, 24, 72, -4, 36, -66, 32, -6),
        6: (0, 64, 174, 339, 113, 204, 168, -847, 783, -336, 58),
    }
    for n in range(13):
        numerator = row_numerator(n)
        check(sum(numerator) == factorial(n), f"V_{n}(1)")
        if n >= 3:
            check(len(numerator) - 1 == 2 * n - 2, f"degree of V_{n}")
        if n in barker:
            check(numerator == barker[n], f"Barker numerator at n={n}")
    print("Positive-width row generating functions agree with A250352 through A250355.")


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def coprime(p, q, prime=1_000_000_007):
    """Euclidean algorithm over F_prime. Require Q to keep its full degree."""
    a = [v % prime for v in q]
    b = trim([v % prime for v in p])
    check(a[-1] != 0, "bad prime for the leading coefficient of Q")
    while b:
        inv = pow(b[-1], -1, prime)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            factor = a[-1] * inv % prime
            for j, coefficient in enumerate(b):
                a[shift + j] = (a[shift + j] - factor * coefficient) % prime
            trim(a)
        a, b = b, a
    return len(a) == 1


def bound(k):
    """A proved upper bound, also valid for the two degenerate widths."""
    return 1 if k < 2 else 3 << (k - 2)


def horner(transfer, q):
    """Return the proposed numerator and the residual state."""
    d = len(q) - 1
    start = transfer.initial
    vector = start
    p = [vector[0]]
    for j, coefficient in enumerate(q[1:], 1):
        vector = [
            entry + coefficient * base
            for entry, base in zip(transfer.advance(vector), start)
        ]
        if j < d:
            p.append(vector[0])
    return trim(p), vector


def determinant(a):
    """Bareiss elimination with row exchanges. The empty determinant is one."""
    if not a:
        return 1
    b = [list(row) for row in a]
    size = len(b)
    prev, sign = 1, 1
    for j in range(size - 1):
        i = next((i for i in range(j, size) if b[i][j]), None)
        if i is None:
            return 0
        if i != j:
            b[i], b[j] = b[j], b[i]
            sign = -sign
        pivot = b[j][j]
        for row in b[j + 1:]:
            for col in range(j + 1, size):
                row[col], rem = divmod(pivot * row[col] - row[j] * b[j][col], prev)
                check(rem == 0, "inexact division in determinant")
        prev = pivot
    return sign * b[-1][-1]


def check_weighted():
    """The positive symmetric specialization in Appendix E has order 11."""
    k = 4
    weights = (8, 54, 27, 54, 8)
    targets = Transfer(k).targets

    def advance(v):
        out = [0] * len(v)
        for mask, row in enumerate(targets):
            for dest in row:
                # Restore the departing bit, then remove positions filled earlier.
                added = ((dest << 1) | 1) ^ mask
                term = v[mask]
                for bit in range(k + 1):
                    if added & (1 << bit):
                        term *= weights[k - bit]
                out[dest] += term
        return out

    hidden = [0, 0, -1, 8, 0, 12, -38, -440, 0, 0, -8, -80, 0, -192, -304, 15488]
    check(hidden[0] == 0 and any(hidden) and advance(hidden) == [-12*x for x in hidden],
          "weighted eigenvector")
    u = [0] * 15 + [1]
    for _ in range(k):
        u = advance(u)
    terms = []
    for _ in range(21):
        terms.append(u[0] % 5)
        u = advance(u)
    check(determinant([terms[i:i+11] for i in range(11)]) % 5 == 3,
          "weighted Hankel determinant")


def check_update(transfer, p, inverse):
    """Check the rank-one determinant and all available reciprocal coefficients."""
    # On the full space, r is the empty row of M^(k+1). The extra nilpotent
    # part contributes a factor of one to the characteristic determinant.
    size = len(transfer.targets)
    r = [1] + [0] * (size - 1)
    for _ in range(transfer.k + 1):
        r = [sum(r[t] for t in targets) for targets in transfer.targets]

    def modified(x):
        y = transfer.advance(x)
        y[-1] -= sum(a * b for a, b in zip(r, x))
        return y

    x = [0] * (size - 1) + [1]
    for j, coefficient in enumerate(inverse[1:], 1):
        check(sum(a * b for a, b in zip(r, x)) == -coefficient,
              f"reciprocal coefficient {j} at k={transfer.k}")
        x = modified(x)

    # Newton identities determine det(I-zB) through its maximum possible degree.
    trace = [0] * (size + 1)
    for i in range(size):
        x = [0] * size
        x[i] = 1
        for j in range(1, size + 1):
            x = modified(x)
            trace[j] += x[i]
    check(p[0] == 1 and len(p) <= size + 1, "invalid numerator")
    for j in range(1, size + 1):
        expected = -j * p[j] if j < len(p) else 0
        actual = sum(p[t] * trace[j-t] for t in range(min(j, len(p))))
        check(expected == actual, f"numerator coefficient {j} at k={transfer.k}")


def check_minors():
    """Compare the three integral determinants in Section 8 and Appendix D."""
    columns = json.loads(Path(__file__).with_name("coefficients.json").read_text())["columns"]
    for k in range(2, 7):
        d = bound(k)
        gap = 3 * (k - 1)
        m = d - gap
        transfer = Transfer(k)
        keep = [i for i in range(1 << k) if i >> (k - 2) != 2]
        check(len(keep) == d, f"coordinate count at k={k}")
        state = [0] * ((1 << k) - 1) + [1]
        orbit = []
        for _ in range(d):
            orbit.append([state[i] for i in keep])
            state = transfer.advance(state)
        square = determinant(orbit) ** 2

        a = list(transfer.terms(2 * d - 1))
        h = determinant([a[j:j+d] for j in range(d)])
        check(h == (-square if k in (2, 4) else square) and h, f"Hankel sign at k={k}")

        # Compute 1/F only through degree 2*d-gap-1.
        inv = [1]
        for n in range(1, 2 * d - gap):
            inv.append(-sum(a[i] * inv[n-i] for i in range(1, n+1)))
        b = [-x for x in inv[gap+1:]]
        tail = determinant([b[j:j+m] for j in range(m)])
        sign = (-1 if k <= 4 else 1) * (-1) ** (gap // 2)
        check(tail == sign * square, f"smaller determinant at k={k}")
        check_update(transfer, columns[str(k)]["P"], inv)
        if k == 4:
            check(b == [-42, -49, 9, 42, 49] and square == 316**2, "width 4 example")
    print("Checked both signs, the orbit determinant and the rank-one update for 2 <= k <= 6.")


def check_expansions(transfer, p, q):
    """Compare both binary expansions with an exact column certificate."""
    k = transfer.k
    counts = list(transfer.terms(2 * k + 4))
    if k % 2:
        support = (0, 4, 6)
        end = 2 * k - 4
        gap = 4 * k - 2
        precision = k - 1
        offsets = [0, 2]
    else:
        support = (0, 1, 2, 4)
        end = 2 * k
        gap = 3 * k - 3
        precision = 2 * k - 2
        bits = COEFFICIENTS[k // 2 % 7]
        offsets = [0, 2] + [k - 1 + 2 * i for i, bit in enumerate(bits) if bit == "1"]
        if k % 14 == 12:
            check(counts[2 * k] % 2 == 0, f"binary T(2k,k) at k={k}")
        if k % 14 in (0, 4):
            check(counts[-1] % 2 == 1, f"binary T(2k+3,k) at k={k}")

    for n in range(end):
        check(counts[n] % 2 == int(n in support), f"binary T({n},{k})")
    # Reverse the nonzero parts of P and Q after reduction modulo two.
    binary_degree = max(i for i, c in enumerate(p) if c % 2)
    check(len(q) - 1 - binary_degree == gap, f"binary degree difference at k={k}")
    for j in range(precision):
        expected = sum(q[-1 - (j - i)] for i in offsets if 0 <= j - i < len(q))
        actual = p[binary_degree - j] if j <= binary_degree else 0
        check((actual - expected) % 2 == 0, f"binary offset {j} at k={k}")


def certify(transfer, q):
    """Verify the integer vector identity by Horner's rule and return P."""
    k = transfer.k
    d = len(q) - 1
    check(d == bound(k), f"order at k={k}")
    leading = -2 if k == 1 else (-1 if k in (3, 4) else 1)
    check(q[0] == 1 and q[-1] == leading, f"endpoints at k={k}")
    p, vector = horner(transfer, q)
    check(not any(vector), f"integer vector identity failed at k={k}")
    check(p[0] == 1 and coprime(p, q), f"coprimality at k={k}")
    if k >= 2:
        first = (-1) ** (k // 2) if k % 2 == 0 else 2 ** ((k - 3) // 2)
        check(d + 1 - len(p) == 3 * (k - 1), f"degree difference at k={k}")
        check(p[-1] == -first * q[-1], f"leading coefficient at k={k}")
        # The leading coefficient of Q is a unit, so reduction preserves its
        # degree. Cancelling a common factor preserves the degree difference.
        if k != 3:
            check_expansions(transfer, p, q)
    return p


def first_prime(k):
    # Known Mersenne primes. A small first modulus only costs extra passes.
    exponent = 127 if k <= 8 else {9: 521, 10: 521, 11: 607, 12: 1279, 13: 2203}.get(k, 4423)
    return (1 << exponent) - 1


def primes(k):
    first = first_prime(k)
    yield first
    # Distinct odd primes for Chinese remaindering if a single pass fails.
    n = 1_000_000_007
    while True:
        if n != first and all(n % i for i in range(3, isqrt(n) + 1, 2)):
            yield n
        n += 2


def candidate(transfer, prime):
    """Berlekamp-Massey proposes coefficients. The proof checks them separately."""
    d = bound(transfer.k)
    terms = []
    vector = transfer.initial
    for _ in range(2 * d):
        terms.append(vector[0] % prime)
        vector = [v % prime for v in transfer.advance(vector)]
    q, previous = [1], [1]
    length, shift, old_error = 0, 1, 1
    for i, term in enumerate(terms):
        error = (term + sum(q[j] * terms[i - j] for j in range(1, len(q)))) % prime
        if error:
            saved = q.copy()
            factor = error * pow(old_error, -1, prime) % prime
            q.extend([0] * max(0, shift + len(previous) - len(q)))
            for j, c in enumerate(previous):
                q[shift + j] = (q[shift + j] - factor * c) % prime
            if 2 * length <= i:
                previous, old_error = saved, error
                length, shift = i + 1 - length, 0
        shift += 1
    return [x if x <= prime // 2 else x - prime for x in trim(q)]


def vanishes(transfer, residual):
    # The scalar residual follows the proved order-d recurrence. Test d terms
    # even if the vector identity fails, as some states may be unobservable.
    for _ in range(bound(transfer.k)):
        if residual[0]:
            return False
        if not any(residual):
            return True
        residual = transfer.advance(residual)
    return True


def minimal_fraction(transfer, moduli):
    """Recover the reduced integer fraction, even if the order is below the bound."""
    d = bound(transfer.k)
    modulus, residues = 1, []
    for prime in moduli:
        current = candidate(transfer, prime)
        if len(current) < len(residues):
            continue  # Extra cancellation at this prime.
        if len(current) > len(residues):
            modulus, residues = 1, [0] * len(current)
        inv = pow(modulus, -1, prime)
        residues = [
            a + modulus * (((b - a) * inv) % prime)
            for a, b in zip(residues, current)
        ]
        modulus *= prime
        q = [x if x <= modulus // 2 else x - modulus for x in residues]
        check(2 <= len(q) <= d + 1 and q[0] == 1, "invalid candidate")
        p, residual = horner(transfer, q)
        if not vanishes(transfer, residual):
            continue
        # Try a small modulus before a potentially very large Mersenne prime.
        # The last prime always preserves the candidate's denominator degree.
        small = 1_000_000_007
        if (q[-1] % small and coprime(p, q, small)) or coprime(p, q, prime):
            return p, q
    raise ArithmeticError("ran out of moduli before certifying a fraction")


def check_recovery():
    check(minimal_fraction(Transfer(0), primes(0)) == ([1], [1, -1]), "width zero")

    # The second state is invisible in the scalar output.
    class Hidden:
        k, initial = 2, [1, 1]

        def advance(self, v):
            return [v[0], 2 * v[1]]

    check(minimal_fraction(Hidden(), [3]) == ([1], [1, -1]), "hidden state")

    # Modulo 101 the order drops to one. Three further primes still
    # give too small a product to recover the coefficient -103.
    class Retry:
        k, initial = 2, [1, 1]

        def advance(self, v):
            return [v[1], 103 * v[1] - v[0]]

    result = minimal_fraction(Retry(), [101, 3, 5, 7, 11])
    check(result == ([1, -102], [1, -103, 1]), "reconstruction after cancellation")
    print("Scalar cancellation and coefficient reconstruction checks passed.")


def check_formulas():
    """Prove the seven row and seven column formulas from the stored coefficients."""
    data = json.loads(Path(__file__).with_name("coefficients.json").read_text())
    # row_of_certificate needs n+1 distinct widths in the polynomial range.
    # Use the transfer directly, independently of both row algorithms.
    values = {k: list(Transfer(k).terms(8)) for k in range(1, 13)}
    for n in range(1, 8):
        polynomial = data["rows"][str(n)]
        check(len(polynomial) == n + 1 and polynomial[-1] == 1, f"row degree at n={n}")
        first = max(1, n - 2)
        for k in range(first, first + n + 1):
            check(evaluate(polynomial, k) == values[k][n], f"row certificate n={n}, k={k}")
    print("Certified seven row polynomials using 35 exact transfer entries.")

    # recurrence_of_certificate uses the forward vector identity in certify().
    for k in range(1, 8):
        entry = data["columns"][str(k)]
        q = entry["Q"]
        p = certify(Transfer(k), q)
        check(p == entry["P"], f"stored numerator at k={k}")
        report_order(k, p, q)
    print("Certified seven column recurrences. All 14 OEIS formulas passed.")
    return data


def report_order(k, p, q):
    print(f"k={k:2d}  minimal order {len(q)-1:4d}  numerator degree {len(p)-1:4d}", flush=True)


def check_certificates(extended):
    data = check_formulas()
    for n in range(1, 8):
        check(list(row(n)) == data["rows"][str(n)], f"row polynomial n={n}")
    print("All seven OEIS row polynomials agree coefficient by coefficient.")
    for k in range(1, 13 if extended else 9):
        transfer = Transfer(k)
        q = candidate(transfer, first_prime(k))
        if k <= 8:
            check(minimal_fraction(transfer, primes(k)) == (data["columns"][str(k)]["P"], q),
                  f"reduced fraction at k={k}")
            check(q == data["columns"][str(k)]["Q"], f"regenerated denominator at k={k}")
        if k <= 7:  # Already certified directly from the stored denominator.
            continue
        p = certify(transfer, q)
        if k == 8:
            check(p == data["columns"]["8"]["P"], "stored numerator at k=8")
        report_order(k, p, q)


def read_table(folder, sequence, start, size):
    path = folder / f"b{sequence:06d}.txt"
    values = []
    for line in path.read_text().splitlines():
        line = line.partition("#")[0].strip()
        if line:
            index, value = map(int, line.split())
            check(index == start + len(values), f"unexpected index {index} in {path}")
            values.append(value)
    check(len(values) >= size, f"short b-file {path}")
    return values[:size]


def check_oeis(folder):
    """Check the specified snapshots, allowing new terms after their last index."""
    checked = 0
    for k in range(2, 8):
        sequence, start, size = (76264, 0, 1001) if k == 2 else (250343 + k, 1, 210)
        values = read_table(folder, sequence, start, size)
        computed = list(Transfer(k).terms(start + size))[start:]
        check(values == computed, f"column mismatch in A{sequence:06d}")
        checked += size
    for n in range(3, 8):
        sequence = 250349 + n
        size = 91 if n == 7 else 210
        values = read_table(folder, sequence, 1, size)
        polynomial = row(n)
        for k, value in enumerate(values, 1):
            exact = evaluate(polynomial, k) if k >= n - 2 else partition_count(n, k)
            check(exact == value, f"A{sequence}, k={k}")
        checked += size

    # Antidiagonals start at n=1 and run toward k=1.
    table = read_table(folder, 250351, 1, 418)
    columns = {k: list(Transfer(k).terms(30)) for k in range(1, 14)}
    rows = {n: row(n) for n in range(1, 16)}
    n, k = 1, 1
    for index, value in enumerate(table, 1):
        if k in columns:
            exact = columns[k][n]
        else:
            check(k >= n - 2, "entry outside polynomial range")
            exact = evaluate(rows[n], k)
        check(exact == value, f"A250351 at index {index}, n={n}, k={k}")
        n, k = (n + 1, k - 1) if k > 1 else (1, n + 1)
    print(f"All {len(table)} A250351 entries and {checked} linked b-file entries agree.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--oeis", type=Path, help="directory containing the OEIS b-files")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--formulas", action="store_true", help="only certify the 14 OEIS formulas")
    modes.add_argument("--extended", action="store_true", help="also certify k=9..12, the proportional bound and seven blocks")
    modes.add_argument("--column", type=int, help="emit reduced P and Q for one width")
    args = parser.parse_args()
    if (args.column is not None or args.formulas) and args.oeis:
        parser.error("--oeis cannot be combined with --column or --formulas")
    if args.column is not None:
        if args.column < 0:
            parser.error("--column requires a nonnegative width")
        p, q = minimal_fraction(Transfer(args.column), primes(args.column))
        # Only our own computed coefficients are converted to decimal here.
        if hasattr(sys, "set_int_max_str_digits"):
            sys.set_int_max_str_digits(0)
        print(json.dumps({"P": p, "Q": q}))
    elif args.formulas:
        check_formulas()
    else:
        check_recovery()
        check_minors()
        check_weighted()
        check_binary(args.extended)
        if args.extended:
            check_strips()
        check_ramps()
        check_entries()
        check_row_series()
        check_certificates(args.extended)
    if args.oeis:
        check_oeis(args.oeis)


if __name__ == "__main__":
    main()
