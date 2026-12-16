"""Run the 48-shortcut search and independently replay all record starts."""

from __future__ import annotations

from pathlib import Path
import subprocess
import tempfile


def trace(x: int) -> tuple[list[int], int]:
    if x <= 1:
        raise ValueError("first descent requires a start above one")
    path = [x]
    while path[-1] != 1:
        if len(path) > 10000:
            raise ArithmeticError(f"unresolved start {x}")
        y = path[-1]
        path.append(3*y+1 if y % 2 else y//2)
    return path, next(i for i, y in enumerate(path) if y < x)


def partner(x: int, y: int, budget: int) -> tuple[int, int] | None:
    """Search all ordinary predecessors by breadth, with no height cutoff."""
    level = [y]
    for t in range(budget+1):
        if min(level) < x:
            return t, min(level)
        if t < budget:
            level = [2*z for z in level] + [(z-1)//3 for z in level if z % 6 == 4]
    return None


def first(path: list[int], budget: int = 32) -> tuple[int, int, int]:
    for i, y in enumerate(path):
        p = partner(path[0], y, budget)
        if p is not None:
            return i, *p
    raise AssertionError("descent must provide a partner")


def report(lines: list[str]) -> dict[str, tuple[int, int]]:
    records = {}
    pending = []
    done = retry = 0
    for line in lines:
        name, *row = line.split()
        if name == "deferred":
            pending.append(int(row[0]))
        elif name == "done":
            done = int(row[0])
        elif name == "retry":
            retry = int(row[0])
        else:
            t, n = map(int, row)
            records[name] = (t, -n)
    assert retry == len(set(pending)) == len(pending)
    assert done+retry == 2**27 - 2**23
    print("checked by C++", done, "arbitrary-precision replays", retry)
    for n in pending:
        assert 2**71 <= n < 2**75 and (n+1) % 2**48 == 0
        path, d = trace(n)
        records["descent"] = max(records["descent"], (d, -n))
        records["arrival"] = max(records["arrival"], (len(path)-1, -n))
        for name in ["meeting", "periodic_filter"]:
            if name == "periodic_filter" and n % 9 not in (1, 7):
                continue
            if d >= records[name][0]:
                records[name] = max(records[name], (first(path)[0], -n))
    assert set(records) == {"meeting", "periodic_filter", "descent", "arrival"}
    for n in sorted({-item[1] for item in records.values()}):
        path, d = trace(n)
        assert 2**71 <= n < 2**75 and (n+1) % 2**48 == 0
        assert path[96] == 3**48*((n+1)//2**48)-1
        t, j, z = first(path)
        assert 0 < z < n and j <= 32
        y = z
        for _ in range(j):
            y = 3*y+1 if y % 2 else y//2
        assert y == path[t]
        for name, (time, neg) in records.items():
            if -neg == n:
                if name == "periodic_filter":
                    assert n % 9 in (1, 7)
                observed = {"meeting": t, "periodic_filter": t, "descent": d,
                            "arrival": len(path)-1}
                assert observed[name] == time
                print("record", name, time, n)
        print("trace", n, "mod9", n % 9, "descent", d, path[d], "arrival", len(path)-1,
              "peak", path.index(max(path)), max(path),
              "meeting", t, path[t], "from", z, "in", j)
    return {name: (t, -n) for name, (t, n) in records.items()}


def main() -> None:
    if not __debug__:
        raise RuntimeError("run without -O to retain the replay checks")
    source = Path(__file__).with_suffix(".cpp")
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "long_runs"
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(source), "-o", str(exe)], check=True)
        report(subprocess.check_output([exe], text=True).splitlines())


if __name__ == "__main__":
    main()
