"""Independently count the added triangular prisms from sorted dyadic keys."""

import argparse
from pathlib import Path

import numpy as np


def triangle_counts(path):
    ordered = np.sort(np.fromfile(path,dtype=np.int64))
    levels = np.searchsorted(ordered,np.arange(9,dtype=np.int64)<<40)
    finest = ordered[levels[7]:levels[8]]

    def occupied(x,y,z):
        result = np.zeros(len(x),dtype=bool)
        for level in range(7,-1,-1):
            remaining = np.flatnonzero(~result)
            cells = ordered[levels[level]:levels[level+1]]
            if not len(remaining):
                break
            if not len(cells):
                continue
            shift = 7-level
            key = ((level<<40) | ((x[remaining]>>shift)<<26)
                   | ((y[remaining]>>shift)<<13) | (z[remaining]>>shift))
            position = np.minimum(np.searchsorted(cells,key),len(cells)-1)
            result[remaining] = cells[position]==key
        return result

    totals = []
    for step in (1,-1):
        total = 0
        for end in range(len(finest),0,-600000):
            key = finest[max(0,end-600000):end]
            x = (key>>26)&16383
            y = ((key>>13)&8191)+step
            z = key&8191
            axial = x-8192
            keep = (100*(axial+1)<=-101*2048) | (100*axial>=-99*2048)
            keep &= (y>=1)&(y<=2046)&(z-step>=1)&(z-step<=2046)
            x,y,z = x[keep],y[keep],z[keep]
            vacant = ~occupied(x,y,z)
            total += int(occupied(x[vacant],y[vacant],z[vacant]-step).sum())
        totals.append(total)
    return tuple(totals)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("keys",type=Path,help="binary output of the depth-seven carve")
    counts = triangle_counts(parser.parse_args().keys)
    if counts != (1855066,1794711):
        raise ArithmeticError(f"unexpected prism counts {counts}")
    print(f"lower prisms {counts[0]}\nupper prisms {counts[1]}\ntotal {sum(counts)}")
