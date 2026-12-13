"""Check the formulas for OEIS A250351 using only the Python standard library."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import factorial
from pathlib import Path
import json

from arrays import Transfer, count, evaluate, partition_count, row, row_numerator


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def direct(n, k):
    choices = (range(i, i + k + 1) for i in range(n))
    return sum(max(Counter(w).values(), default=0) <= 2 for w in product(*choices))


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


def certify(transfer, q):
    """Verify the integer vector identity by Horner's rule and return P."""
    k = transfer.k
    d = len(q) - 1
    check(d == (1 if k == 1 else 3 << (k - 2)), f"order at k={k}")
    check(q[0] == 1 and abs(q[-1]) == (2 if k == 1 else 1), f"endpoints at k={k}")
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
    check(not any(vector), f"integer vector identity failed at k={k}")
    trim(p)
    check(p[0] == 1 and coprime(p, q), f"coprimality at k={k}")
    if k >= 2:
        first = (-1) ** (k // 2) if k % 2 == 0 else 2 ** ((k - 3) // 2)
        check(d + 1 - len(p) == 3 * (k - 1), f"degree difference at k={k}")
        check(p[-1] == -first * q[-1], f"leading coefficient at k={k}")
    return p


def candidate(transfer):
    """Berlekamp-Massey supplies a candidate only. certify() checks it over Z."""
    k = transfer.k
    d = 1 if k == 1 else 3 << (k - 2)
    # Known Mersenne primes large enough for the tested coefficients.
    exponent = 127 if k <= 8 else {9: 521, 10: 521, 11: 607, 12: 1279}[k]
    prime = (1 << exponent) - 1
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
    return [x if x <= prime // 2 else x - prime for x in q]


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
        q = candidate(transfer)
        if k <= 8:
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
    modes.add_argument("--extended", action="store_true", help="also certify k=9 through 12")
    modes.add_argument("--column", type=int, choices=range(1, 13), help="emit certified P and Q")
    args = parser.parse_args()
    if (args.column or args.formulas) and args.oeis:
        parser.error("--oeis cannot be combined with --column or --formulas")
    if args.column:
        transfer = Transfer(args.column)
        q = candidate(transfer)
        print(json.dumps({"P": certify(transfer, q), "Q": q}))
    elif args.formulas:
        check_formulas()
    else:
        check_entries()
        check_row_series()
        check_certificates(args.extended)
    if args.oeis:
        check_oeis(args.oeis)


if __name__ == "__main__":
    main()
