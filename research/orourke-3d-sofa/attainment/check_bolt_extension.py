"""Check the diameter and volume arithmetic used in BOLT_EXTENSION.md.

Pass the original k4-zenodo-companion.zip from Zenodo record 24747014.
No code from the archive is executed. The check does not replay the
published proofs of connectedness, disjointness or collision avoidance.
"""

import argparse
import hashlib
import io
import json
import lzma
import struct
import tarfile
import zipfile
from fractions import Fraction
from pathlib import Path

DIGEST = "3a9ccda0e4febe2c2a951ab34b307077c057fe6f3d512d39f4b1e8dab61ef8ac"
Q = 2**19
VOLUME = Fraction(208548717602189011, 108086391056891904)


def require(condition, description):
    if not condition:
        raise ValueError(description)


def data(path):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == DIGEST, "unexpected companion archive")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        replay = archive.read("k4-primary-replay.tar.xz")
    with tarfile.open(fileobj=io.BytesIO(replay), mode="r:xz") as source:
        knots = json.loads(source.extractfile("k4-adaptive/lower/free_quaternions.json").read())
        body = lzma.decompress(source.extractfile("k4-adaptive/free.adapt.xz").read())
    return knots, body


def check_knots(knots):
    # The source uses the quaternion order x, y, z, w, with w real.
    require(len(knots) == 8196, "wrong path")
    require(knots[0] == [[0, 0, 0, 1], [-3 * Q, 0, 0]], "start")
    require(knots[1] == [[0, 0, 0, 1], [Q, 0, 0]], "first turn")
    require(knots[4097] == [[1, 1, 1, 1], [0, 1677722, 0]], "middle")
    length = Fraction(knots[4097][1][1], Q)
    require(length**2 + 2 < 16, "diameter from the poses")
    return length


def check_body(body):
    magic, unit, count = struct.unpack_from("<8sii", body)
    require((magic, unit, count) == (b"K4ADAPT1", Q, 100018), "wrong mesh")
    offset = 16
    xmin, xmax, mass, bands = 0, -4 * Q, 0, 0
    for _ in range(count):
        y0, y1, a0, b0, a1, b1, n = struct.unpack_from("<7i", body, offset)
        offset += 28
        require(0 <= y0 < y1 <= Q, "strip bounds")
        if n == 0:
            # The file has two empty end cells with reversed dummy bounds.
            continue
        require(0 <= a0 <= b0 <= Q and 0 <= a1 <= b1 <= Q, "transverse bounds")
        require(0 <= n <= 64, "band count")
        bands += n
        for _ in range(n):
            lo, hi, *delta = struct.unpack_from("<14i", body, offset)
            offset += 56
            lower = [lo + e for e in delta[:6]]
            upper = [hi + e for e in delta[6:]]
            require(max(lower) <= lo < hi <= min(upper), "band order")
            xmin = min(xmin, *lower)
            xmax = max(xmax, *upper)
            for start, width in ((0, b0 - a0), (3, b1 - a1)):
                heights = sum(upper[i] - lower[i] for i in range(start, start + 3))
                mass += (y1 - y0) * width * heights
    require(offset == len(body) and bands == 149901, "mesh length")
    volume = Fraction(mass, 6 * Q**3)
    require(volume == VOLUME > Fraction(1929463, 1000000), "volume")
    return Fraction(xmin, Q), Fraction(xmax, Q), volume


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    knots, body = data(args.archive)
    length = check_knots(knots)
    low, high, volume = check_body(body)
    require(-length <= low < high <= 0, "mesh outside the pose bounds")
    print(f"Axial interval [{low}, {high}]")
    print(f"Diameter squared <= {(high - low)**2 + 2} <= {length**2 + 2} < 16")
    print(f"Volume sum {volume} > 1929463/1000000")


if __name__ == "__main__":
    main()
