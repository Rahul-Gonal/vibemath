# Written on the Wall II — Conjecture 189: Verification & Frontier Benchmark Report

## 1. Summary of Findings
Assuming Easwar–Johari Theorem B ($2$-connected, $\operatorname{diam}(G) \ge 3$, $n \ge 2 d_2 + 4$):
- **Closed $n = 11, 12, 13$ (all $D \in [2, \lfloor(n-4)/2\rfloor]$) and $n = 14$ (ALL $D \in \{2, 3, 4, 5\}$) to exact `UNSAT` ($s = 0$).**
- In particular, **`n = 14, D = 5, s = 0`** (where prior partial-symmetry runs timed out at 280s) closed to exact **`UNSAT` in `17.973s` parallel wall time** (`56.251s` summed CPU across $d_1 \in \{2, 3, 4, 5\}$, `173` CEGAR iterations, `20` 1-cut clauses + `2,384` Hamiltonian-path blocking clauses, all `2,404` blocking-log entries independently verified).
- **Cut-Constrained SAT (`s = 0`):** All `64` `(n, D, C)` instances across $n \in [12, 15]$, $D \in [2, \lfloor(n-4)/2\rfloor]$, $C \in [2, \lfloor(n-2)/2\rfloor]$ closed to **`UNSAT` in `4.525s` summed CPU** (max single task `0.744s`).
- **Slack Ladder & Cut-Constrained `s = 1` discoveries:**
  - $s^*(10) = 1$ (verified witness: $d_2 = 4, \operatorname{diam} = 3, \max \operatorname{dist}_{\text{even}} = 6$)
  - $s^*(11) = 2$ (verified witness: $d_1 = d_2 = 2, \operatorname{diam} = 3, \max \operatorname{dist}_{\text{even}} = 5$; all $s=1$ $D \in [2, 7]$ UNSAT)
  - $s^*(12) = 1$ (verified witness: $d_2 = 5, \operatorname{diam} = 3, \max \operatorname{dist}_{\text{even}} = 7$)
  - $n = 14, D = 6, C = 6, s = 1$ Cut-SAT witness confirmed ($d_1 = 2, d_2 = 6, \operatorname{diam} = 3, \max \operatorname{dist}_{\text{even}} = 8, c(G-S) = 8$), proving $s^*(14) = 1$.

---

## 2. Mandatory Verification Gates (Gates 1–5)
All gates executed via `make test` (`clang++ -std=c++23` release + `-fsanitize=address,undefined`):
1. **Verifier lock & self-test:** `verifier/verify_189.py` locked read-only (`0o444`) and passed `--self-test`.
2. **Brute-force encoding soundness ($n = 5, 6, 7$):** Passed all `144` `(n, D, s, min_diam)` checks across both `degree` and `star` symmetry-breaking modes and cross-checked `6,878` graphs across `verify_189.py`, `liboracle189.dylib`, and `liboracle189_asan.dylib` (`test_oracle_asan --stdin-batch`).
3. **Slack-ladder positive controls ($n = 10, d_2 = 4, s = 1$):** Full CEGAR (`0.367s`) and Cut-SAT `C=4` (`0.051s`) both recovered verified `max_dist_even = 6` witnesses.
4. **Blocking-log replay & DRAT proofs:** Verified `0` discrepancies across `n=10 D=3`, `n=11 D=2,3`, `n=12 D=4`, and `n=14 D=5` (`d1=2..5`, `2,404` entries) plus DRAT emission for $n = 10, 11$.
5. **ASan/UBSan clean pass:** `test_oracle_asan`, `engine_dense_sample_asan --self-test`, and `engine_dense_sample_asan --n 16` exited `0` with zero sanitizer errors.

---

## 3. Exact CEGAR Reproduction (`s = 0`, `WORKERS=8`, `TIMEOUT=300`)

### A. $n = 11, 12, 13$ (`results/repro_n11_13.json`)
| $n$ | $D = d_2$ | Status | Max Slice Wall (s) | Sum CPU (s) | Iters | 1-Cut Blocks | Ham-Path Blocks |
|---:|---:|:---:|---:|---:|---:|---:|---:|
| 11 | 2 | UNSAT | 0.165 | 0.165 | 1 | 0 | 0 |
| 11 | 3 | UNSAT | 0.971 | 1.264 | 2 | 0 | 0 |
| 12 | 2 | UNSAT | 0.237 | 0.237 | 1 | 0 | 0 |
| 12 | 3 | UNSAT | 2.938 | 4.457 | 2 | 0 | 0 |
| 12 | 4 | UNSAT | 3.143 | 6.624 | 23 | 4 | 256 |
| 13 | 2 | UNSAT | 0.459 | 0.459 | 1 | 0 | 0 |
| 13 | 3 | UNSAT | 10.863 | 15.299 | 2 | 0 | 0 |
| 13 | 4 | UNSAT | 17.291 | 31.877 | 27 | 3 | 336 |

### B. $n = 14$ (`results/repro_n14.json` & isolated `results/bench_n14_D5_parallel.json`)
| $n$ | $D = d_2$ | Status | Max Slice Wall (s) | Sum CPU (s) | Iters | 1-Cut Blocks | Ham-Path Blocks | Total Blocking Clauses |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| 14 | 2 | UNSAT | 0.508 | 0.508 | 1 | 0 | 0 | 0 |
| 14 | 3 | UNSAT | 61.389 | 96.170 | 2 | 0 | 0 | 0 |
| 14 | 4 | UNSAT | 50.805 | 132.745 | 3 | 0 | 0 | 0 |
| 14 | 5 | UNSAT | 29.000 | 86.947 | 173 | 20 | 2384 | 2404 |
| 14 (isolated) | 5 | UNSAT | **17.973** | **56.251** | **173** | **20** | **2384** | **2404** |

Isolated `n = 14, D = 5, s = 0` per-$d_1$ breakdown (`--workers 4`):
- `d1=2`: `14.727s`, `iters=1`, `cuts=0`, `paths=0` (`vars=9535`, `base_cls=35163`)
- `d1=3`: `17.973s`, `iters=70`, `cuts=3`, `paths=1056` (`vars=9530`, `base_cls=35152`)
- `d1=4`: `14.914s`, `iters=56`, `cuts=8`, `paths=752` (`vars=9525`, `base_cls=35141`)
- `d1=5`: `8.638s`, `iters=46`, `cuts=9`, `paths=576` (`vars=9520`, `base_cls=35130`)

---

## 4. Cut-Constrained SAT Pilot (`n = 12..15`)
- `results/cut_sweep_s0.json` ($s=0$): `64` `(n, D, C)` tasks — **64 UNSAT**, `0` SAT, `0` TIMEOUT; max single task wall `0.744s`, summed CPU `4.525s`.
- `results/cut_sweep_s1.json` ($s=1$): `155` `(n, D, C)` tasks — `153` UNSAT, **`2` SAT**, `0` TIMEOUT; max single task wall `17.850s`, summed CPU `60.993s`:
  - `n=12, D=5, C=5, s=1`: `d1=2, d2=5, diam=3, max_dist_even=7, comps=7`
  - `n=14, D=6, C=6, s=1`: `d1=2, d2=6, diam=3, max_dist_even=8, comps=8`

---

## 5. Dense-Feasible C++23 Search Pilot (`n = 16..36`, `threads=8`, `steps=40000/thread`)
| $n$ | Seeding | Wall (s) | Steps | Feasible Moves Accepted | Min Pósa Hits | Max Cut Margin | Hit |
|---:|:---|---:|---:|---:|---:|---:|:---:|
| 16 | `results/sat_seeds.jsonl` | 0.0219 | 320000 | 586 | 32/32 | -1 | NO |
| 20 | $C_7$ blow-up manifold | 0.0225 | 320000 | 1197 | 32/32 | -1 | NO |
| 24 | $C_7$ blow-up manifold | 0.0262 | 320000 | 2320 | 32/32 | -1 | NO |
| 32 | $C_7$ blow-up manifold | 0.0549 | 320000 | 6761 | 32/32 | -1 | NO |
| 36 | $C_7$ blow-up manifold | 0.0715 | 320000 | 7361 | 32/32 | -1 | NO |

---

## 6. Single-Line Launch Commands
- **(a) Exact CEGAR push ($n = 14 \dots 18$, $s = 0$):**
  ```bash
  .venv/bin/python src/cegar_sat.py --n-min 14 --n-max 18 --slack 0 --workers 8 --timeout 1800 --out results/cegar_push_n14_18.json
  ```
- **(b) Exact slack ladder $s^*(n)$ ($n = 10 \dots 15$):**
  ```bash
  .venv/bin/python src/cegar_sat.py --n-min 10 --n-max 15 --slack-ladder --max-slack 5 --workers 8 --timeout 600 --out results/slack_ladder_n10_15.json
  ```
- **(c) Cut-Constrained SAT sweep ($n = 12 \dots 22$, $s = 0$):**
  ```bash
  .venv/bin/python src/cegar_sat.py --n-min 12 --n-max 22 --slack 0 --cut-sweep --workers 8 --timeout 600 --out results/cut_sweep_n12_22_s0.json
  ```
- **(d) Dense-feasible C++23 hunt ($n = 16 \dots 36$, $s = 0$):**
  ```bash
  for n in $(seq 16 36); do ./build/engine_dense_sample --n "$n" --slack 0 --threads 8 --steps 5000000 --time 120 --seed-file results/sat_seeds.jsonl; done
  ```
