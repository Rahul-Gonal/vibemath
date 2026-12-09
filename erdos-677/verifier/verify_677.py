#!/usr/bin/env python3
"""Deterministic arbitrary-precision oracle for Erdős Problem #677.

Verifies whether a candidate triple (n, m, k) satisfies:
    M(n, k) == M(m, k)
where M(n, k) = lcm(n + 1, n + 2, ..., n + k), using TWO completely
independent verification routines:
  1. Direct arbitrary-precision math.lcm computation.
  2. Independent prime-power valuation maps via deterministic factorization.

Treat this file as READ-ONLY once its self-tests pass.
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

# Deterministic Miller-Rabin bases valid for all n < 2^64 (Sinclair 2011).
_MR_BASES_U64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime(n: int) -> bool:
    """Deterministic primality test for n < 2^64 and strong multi-base MR above."""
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
    """Deterministic Pollard's rho (Brent cycle detection) returning a non-trivial factor of n."""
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
    raise RuntimeError(f"Pollard rho failed to split composite {n}")


def factorize(n: int) -> Dict[int, int]:
    """Return exact prime factorization {prime: exponent} for integer n >= 1."""
    if n < 1:
        raise ValueError(f"factorize requires n >= 1, got {n}")
    if n == 1:
        return {}

    factors: Dict[int, int] = {}
    rem = n

    # Trial division by small primes first.
    for p in _SMALL_PRIMES:
        if p * p > rem:
            break
        if rem % p == 0:
            cnt = 0
            while rem % p == 0:
                rem //= p
                cnt += 1
            factors[p] = factors.get(p, 0) + cnt

    # Also trial divide up to 1000 for speed before rho.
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

    # Self-check: product of prime powers must equal original input n.
    reconstructed = 1
    for p, e in factors.items():
        if e <= 0 or not is_prime(p):
            raise AssertionError(f"Invalid prime factor {p}^{e} for {n}")
        reconstructed *= pow(p, e)
    if reconstructed != n:
        raise AssertionError(f"Factorization mismatch for {n}: got {reconstructed}")

    return factors


def window_lcm_direct(n: int, k: int) -> int:
    """Routine 1: Direct arbitrary-precision LCM of [n+1, ..., n+k]."""
    return math.lcm(*range(n + 1, n + k + 1))


def window_valuation_map(n: int, k: int) -> Dict[int, int]:
    """Routine 2: Independent prime-power valuation map {p: max_exponent} for [n+1, ..., n+k]."""
    val_map: Dict[int, int] = {}
    for x in range(n + 1, n + k + 1):
        xfac = factorize(x)
        for p, e in xfac.items():
            prev = val_map.get(p, 0)
            if e > prev:
                val_map[p] = e
    return val_map


def _is_strict_int(x: object) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def verify_counterexample(
    n: int,
    m: int,
    k: int,
    *,
    allow_overlap_for_testing: bool = False,
    allow_small_k_for_testing: bool = False,
) -> Tuple[bool, str, Dict[str, object]]:
    """Verify candidate (n, m, k) using both independent methods.

    Returns:
        (is_valid, reason, details)
    """
    if not (_is_strict_int(n) and _is_strict_int(m) and _is_strict_int(k)):
        return False, "Precondition failed: n, m, k must be strict ints (not bool/float)", {}

    if n < 0:
        return False, f"Precondition failed: n={n} must be >= 0", {}

    min_k = 1 if allow_small_k_for_testing else 5
    if k < min_k:
        return False, f"Precondition failed: k={k} must be >= {min_k}", {}

    if allow_overlap_for_testing:
        if m <= n:
            return False, f"Precondition failed: m={m} must be > n={n} even in overlap test mode", {}
    else:
        if m < n + k:
            return False, f"Precondition failed: disjointness requires m={m} >= n+k={n + k}", {}

    # Independent Routine 1: direct arbitrary-precision LCM.
    lcm_n = window_lcm_direct(n, k)
    lcm_m = window_lcm_direct(m, k)
    direct_match = (lcm_n == lcm_m)

    # Independent Routine 2: prime-power valuation map.
    map_n = window_valuation_map(n, k)
    map_m = window_valuation_map(m, k)
    map_match = (map_n == map_m)

    if direct_match != map_match:
        raise AssertionError(
            f"Internal oracle disagreement for ({n}, {m}, {k}): "
            f"direct_match={direct_match}, map_match={map_match}"
        )

    details: Dict[str, object] = {
        "n": n,
        "m": m,
        "k": k,
        "direct_match": direct_match,
        "valuation_map_match": map_match,
        "lcm_bit_length": lcm_n.bit_length(),
        "prime_count": len(map_n),
    }

    if direct_match and map_match:
        return True, "Confirmed match by both independent routines", details
    return False, "LCM mismatch", details


def run_self_tests() -> int:
    """Run mandatory adversarial & near-miss self-tests."""
    # 1. Near-miss (n=1, m=2, k=4): lcm(2,3,4,5)=60 == lcm(3,4,5,6)=60
    ok, msg, _ = verify_counterexample(1, 2, 4)
    assert not ok, f"Expected normal rejection for (1,2,4), got ok: {msg}"
    ok, msg, _ = verify_counterexample(1, 2, 4, allow_overlap_for_testing=True)
    assert not ok, f"Expected k=4 rejection without allow_small_k for (1,2,4), got ok: {msg}"
    ok, msg, _ = verify_counterexample(1, 2, 4, allow_small_k_for_testing=True)
    assert not ok, f"Expected overlap rejection without allow_overlap for (1,2,4), got ok: {msg}"
    ok, msg, det = verify_counterexample(
        1, 2, 4, allow_overlap_for_testing=True, allow_small_k_for_testing=True
    )
    assert ok and det["direct_match"] and det["valuation_map_match"], f"Expected match for (1,2,4) with test flags: {msg}"

    # 2. Near-miss (n=2, m=3, k=3): lcm(3,4,5)=60 == lcm(4,5,6)=60
    ok, msg, _ = verify_counterexample(2, 3, 3)
    assert not ok, f"Expected normal rejection for (2,3,3), got ok: {msg}"
    ok, msg, det = verify_counterexample(
        2, 3, 3, allow_overlap_for_testing=True, allow_small_k_for_testing=True
    )
    assert ok and det["direct_match"] and det["valuation_map_match"], f"Expected match for (2,3,3) with test flags: {msg}"

    # 3. Unequal-width near-miss: (5,6,7) vs (14,15), lcm = 210 == 210.
    # Confirms fixed-k constraint of Erdos #677: same n=4, m=13 fails for k=3 and k=2.
    assert math.lcm(5, 6, 7) == 210 == math.lcm(14, 15)
    ok_k3, _, _ = verify_counterexample(4, 13, 3, allow_overlap_for_testing=True, allow_small_k_for_testing=True)
    assert not ok_k3, "Fixed-k=3 check must reject (4, 13, 3)"
    ok_k2, _, _ = verify_counterexample(4, 13, 2, allow_overlap_for_testing=True, allow_small_k_for_testing=True)
    assert not ok_k2, "Fixed-k=2 check must reject (4, 13, 2)"

    # 4. Strict precondition type & domain checks.
    assert not verify_counterexample(True, 10, 5)[0]  # type: ignore[arg-type]
    assert not verify_counterexample(1.0, 10, 5)[0]   # type: ignore[arg-type]
    assert not verify_counterexample(-1, 10, 5)[0]
    assert not verify_counterexample(5, 5, 5, allow_overlap_for_testing=True)[0]
    assert not verify_counterexample(0, 4, 5)[0]      # m < n + k
    assert not verify_counterexample(0, 5, 5)[0]      # disjoint k=5 non-match

    # 5. Factorization & valuation map sanity on larger composite numbers (> 32-bit).
    big_n = 10_000_000_019
    f_big = factorize(big_n * (big_n + 1))
    prod = 1
    for p, e in f_big.items():
        prod *= pow(p, e)
    assert prod == big_n * (big_n + 1)

    print("verify_677.py self-tests PASSED (all 5 test groups).")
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
        description="Deterministic oracle for Erdos Problem #677."
    )
    parser.add_argument("pos_n", nargs="?", help="Lower window start n")
    parser.add_argument("pos_m", nargs="?", help="Upper window start m")
    parser.add_argument("pos_k", nargs="?", help="Window width k")
    parser.add_argument("--n", dest="opt_n", help="Lower window start n")
    parser.add_argument("--m", dest="opt_m", help="Upper window start m")
    parser.add_argument("--k", dest="opt_k", help="Window width k")
    parser.add_argument(
        "--allow-overlap-for-testing",
        action="store_true",
        help="TESTING ONLY: allow overlapping windows (m > n instead of m >= n+k).",
    )
    parser.add_argument(
        "--allow-small-k-for-testing",
        action="store_true",
        help="TESTING ONLY: allow k < 5.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run built-in oracle unit tests and exit.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print structured JSON result.",
    )
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_tests()

    raw_n = args.opt_n if args.opt_n is not None else args.pos_n
    raw_m = args.opt_m if args.opt_m is not None else args.pos_m
    raw_k = args.opt_k if args.opt_k is not None else args.pos_k

    if raw_n is None or raw_m is None or raw_k is None:
        parser.error("Must supply n, m, k (either positionally or via --n/--m/--k), or --self-test")

    try:
        n = _parse_strict_int(raw_n)
        m = _parse_strict_int(raw_m)
        k = _parse_strict_int(raw_k)
    except ValueError as exc:
        if args.json:
            print(json.dumps({"valid": False, "reason": str(exc)}))
        else:
            print(f"REJECTED: {exc}", file=sys.stderr)
        return 1

    ok, reason, details = verify_counterexample(
        n,
        m,
        k,
        allow_overlap_for_testing=args.allow_overlap_for_testing,
        allow_small_k_for_testing=args.allow_small_k_for_testing,
    )

    if args.json:
        print(json.dumps({"valid": ok, "reason": reason, "details": details}))
    else:
        status = "CONFIRMED" if ok else "REJECTED"
        print(f"{status} (n={n}, m={m}, k={k}): {reason}")

    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
