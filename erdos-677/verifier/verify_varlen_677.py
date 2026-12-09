#!/usr/bin/env python3
"""Deterministic arbitrary-precision oracle for variable-length Erdős #677 hits.

Verifies whether a candidate quadruple (n, k, m, l) satisfies:
    M(n, k) == M(m, l)
with:
    n >= 0, k > l >= 2, m >= n + k
using TWO completely independent verification routines:
  1. Direct arbitrary-precision math.lcm computation.
  2. Independent prime-power valuation maps via deterministic factorization.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from typing import Dict, Tuple


_SMALL_PRIMES = (
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
)
_MR_BASES_U64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n: int) -> bool:
    """Deterministic primality test for n < 2^64 and multi-base MR above."""
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False
    if n < 101 * 101:
        return True

    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1

    bases = _MR_BASES_U64 if n < (1 << 64) else _SMALL_PRIMES
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _pollard_rho_factor(n: int) -> int:
    if (n & 1) == 0:
        return 2
    for c in range(1, n):
        y = 2
        m = 128
        g = 1
        r = 1
        q = 1
        x = y
        ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                step = min(m, r - k)
                for _ in range(step):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
            r <<= 1
        if g == n:
            while True:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                if g > 1:
                    break
        if 1 < g < n:
            return g
    raise RuntimeError(f"Pollard rho failed on {n}")


def factorize(n: int) -> Dict[int, int]:
    """Return exact prime factorization {prime: exponent} for n >= 1."""
    if n < 1:
        raise ValueError(f"factorize requires n >= 1, got {n}")
    if n == 1:
        return {}

    factors: Dict[int, int] = {}
    rem = n
    for p in _SMALL_PRIMES:
        if p * p > rem:
            break
        if rem % p == 0:
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            factors[p] = factors.get(p, 0) + cnt

    d = 101
    while d * d <= rem and d <= 1000:
        if rem % d == 0:
            cnt = 0
            while rem % d == 0:
                rem //= d
                cnt += 1
            factors[d] = factors.get(d, 0) + cnt
        d += 2
        if rem % d == 0:
            cnt = 0
            while rem % d == 0:
                rem //= d
                cnt += 1
            factors[d] = factors.get(d, 0) + cnt
        d += 4

    stack = [rem] if rem > 1 else []
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_prime(cur):
            factors[cur] = factors.get(cur, 0) + 1
        else:
            split = _pollard_rho_factor(cur)
            stack.append(split)
            stack.append(cur // split)

    reconstructed = 1
    for p, e in factors.items():
        if e <= 0 or not is_prime(p):
            raise AssertionError(f"Invalid prime factor {p}^{e} for {n}")
        reconstructed *= pow(p, e)
    if reconstructed != n:
        raise AssertionError(f"Factorization mismatch for {n}: got {reconstructed}")
    return factors


def window_lcm_direct(start: int, width: int) -> int:
    return math.lcm(*range(start + 1, start + width + 1))


def window_valuation_map(start: int, width: int) -> Dict[int, int]:
    val_map: Dict[int, int] = {}
    for x in range(start + 1, start + width + 1):
        for p, e in factorize(x).items():
            if e > val_map.get(p, 0):
                val_map[p] = e
    return val_map


def _is_strict_int(x: object) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def verify_varlen(n: int, k: int, m: int, l: int) -> Tuple[bool, str, Dict[str, object]]:
    """Verify M(n, k) == M(m, l) with strict k > l >= 2 and m >= n + k."""
    if not (_is_strict_int(n) and _is_strict_int(k) and _is_strict_int(m) and _is_strict_int(l)):
        return False, "Precondition failed: n, k, m, l must be strict ints", {}
    if n < 0:
        return False, f"Precondition failed: n={n} must be >= 0", {}
    if l < 2:
        return False, f"Precondition failed: l={l} must be >= 2", {}
    if k <= l:
        return False, f"Precondition failed: k={k} must be > l={l}", {}
    if m < n + k:
        return False, f"Precondition failed: disjointness requires m={m} >= n+k={n + k}", {}

    lcm_n = window_lcm_direct(n, k)
    lcm_m = window_lcm_direct(m, l)
    direct_match = (lcm_n == lcm_m)

    map_n = window_valuation_map(n, k)
    map_m = window_valuation_map(m, l)
    map_match = (map_n == map_m)

    if direct_match != map_match:
        raise AssertionError(
            f"Internal varlen oracle disagreement for ({n}, {k}, {m}, {l}): "
            f"direct={direct_match}, map={map_match}"
        )

    details: Dict[str, object] = {
        "n": n,
        "k": k,
        "m": m,
        "l": l,
        "direct_match": direct_match,
        "valuation_map_match": map_match,
        "lcm_bit_length": lcm_n.bit_length(),
        "prime_count": len(map_n),
    }
    if direct_match and map_match:
        return True, "Confirmed variable-length match by both independent routines", details
    return False, "LCM mismatch", details


def run_self_tests() -> int:
    known = [
        (4, 3, 13, 2, 210),
        (3, 4, 19, 2, 420),
        (2, 5, 19, 2, 420),
        (1, 6, 19, 2, 420),
        (0, 7, 19, 2, 420),
        (8, 4, 43, 2, 1980),
        (153, 3, 1363, 2, 1861860),
    ]
    for n, k, m, l, expected_val in known:
        ok, msg, _ = verify_varlen(n, k, m, l)
        assert ok, f"Expected match for ({n},{k},{m},{l}): {msg}"
        assert window_lcm_direct(n, k) == expected_val

    # Precondition & negative rejections
    assert not verify_varlen(0, 7, 1, 6)[0]       # overlapping
    assert not verify_varlen(1, 4, 2, 4)[0]       # k == l
    assert not verify_varlen(4, 3, 13, 1)[0]      # l < 2
    assert not verify_varlen(-1, 3, 13, 2)[0]     # n < 0
    assert not verify_varlen(True, 3, 13, 2)[0]   # type: ignore[arg-type]
    assert not verify_varlen(4, 3, 14, 2)[0]      # mismatch

    print("verify_varlen_677.py self-tests PASSED.")
    return 0


def _parse_strict_int(raw: str) -> int:
    s = raw.strip()
    if not s or (s[0] in "+-" and len(s) == 1):
        raise ValueError(f"Invalid integer: {raw!r}")
    digits = s[1:] if s[0] in "+-" else s
    if not digits.isascii() or not digits.isdigit():
        raise ValueError(f"Invalid integer: {raw!r}")
    return int(s, 10)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic oracle for variable-length Erdos #677 solutions M(n,k)=M(m,l)."
    )
    parser.add_argument("pos_n", nargs="?", help="Lower window start n")
    parser.add_argument("pos_k", nargs="?", help="Lower window width k")
    parser.add_argument("pos_m", nargs="?", help="Upper window start m")
    parser.add_argument("pos_l", nargs="?", help="Upper window width l")
    parser.add_argument("--n", dest="opt_n", help="Lower window start n")
    parser.add_argument("--k", dest="opt_k", help="Lower window width k")
    parser.add_argument("--m", dest="opt_m", help="Upper window start m")
    parser.add_argument("--l", dest="opt_l", help="Upper window width l")
    parser.add_argument("--self-test", action="store_true", help="Run built-in self-tests")
    parser.add_argument("--json", action="store_true", help="Print JSON output")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_tests()

    raw_n = args.opt_n if args.opt_n is not None else args.pos_n
    raw_k = args.opt_k if args.opt_k is not None else args.pos_k
    raw_m = args.opt_m if args.opt_m is not None else args.pos_m
    raw_l = args.opt_l if args.opt_l is not None else args.pos_l
    if raw_n is None or raw_k is None or raw_m is None or raw_l is None:
        parser.error("Must supply n k m l (or --n --k --m --l), or --self-test")

    try:
        n = _parse_strict_int(raw_n)
        k = _parse_strict_int(raw_k)
        m = _parse_strict_int(raw_m)
        l = _parse_strict_int(raw_l)
    except ValueError as exc:
        if args.json:
            print(json.dumps({"valid": False, "reason": str(exc)}))
        else:
            print(f"REJECTED: {exc}", file=sys.stderr)
        return 1

    ok, reason, details = verify_varlen(n, k, m, l)
    if args.json:
        print(json.dumps({"valid": ok, "reason": reason, "details": details}))
    else:
        status = "CONFIRMED" if ok else "REJECTED"
        print(f"{status} (n={n}, k={k}, m={m}, l={l}): {reason}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
