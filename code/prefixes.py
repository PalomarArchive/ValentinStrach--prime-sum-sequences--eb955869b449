"""Indices n <= N with {a(0), ..., a(n)} = {0, ..., n} (complete prefixes of A128280).
Reads a.bin written by `./a128 N`; prints lines "k n" (k-th complete prefix ends at index n)."""
import numpy as np
a = np.fromfile('a.bin', dtype=np.int64)
n = np.arange(len(a))
ends = n[np.maximum.accumulate(a) == n][1:]   # drop n = 0
for k, m in enumerate(ends, 1):
    print(k, m)
