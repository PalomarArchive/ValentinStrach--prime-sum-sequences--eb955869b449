"""Cross-check of the two programs: A128280(n) = f(A055265(n)) for 1 <= n <= N,
where f swaps 1<->2, 3<->4, ...  Run after `./a128 N` and `./b055 N` in the same folder."""
import numpy as np
a = np.fromfile('a.bin', dtype=np.int64)
b = np.fromfile('b.bin', dtype=np.int64)
N = min(len(a), len(b)) - 1
f = lambda x: np.where(x % 2 == 1, x + 1, x - 1)
ok = bool((a[1:N + 1] == f(b[1:N + 1])).all())
print(f"N = {N}: a(n) = f(b(n)) for all 1 <= n <= N: {ok}")
