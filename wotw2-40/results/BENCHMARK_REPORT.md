# Written on the Wall II — Conjecture 40: SAT/CEGAR, Cut-SAT & Tabu Search Benchmark Report

## 1. Conjecture Target & Exact Reductions
We investigated **Written on the Wall II — Conjecture 40**:
for every finite, simple, connected graph $G = (V, E)$ on $n \ge 2$ vertices,
$$\left\lceil \frac{p(G) + b(G) + 1}{2} \right\rceil \le f(G) \iff 2 f(G) \ge p(G) + b(G) + 1,$$
where $p(G)$ is the vertex-disjoint path cover number, $b(G)$ is the maximum induced bipartite order, and $f(G)$ is the maximum induced forest order. A genuine counterexample ($s = 0$) satisfies $2 f(G) \le p(G) + b(G)$, and a slack-$s$ witness satisfies $2 f(G) \le p(G) + b(G) + s$.

Key structural reductions embedded in the pipeline:
1. **Traceable reduction ($p(G) = 1$):** Every connected graph on $n \ge 2$ vertices satisfies $2 f(G) \ge b(G) + 2$, closing $p(G) = 1$ at $s = 0$ and restricting $s = 0$ counterexamples to $2 \le p(G) \le n - 2$ ($n \ge 3$).
2. **Gallai–Milgram bound ($p(G) \le \alpha(G)$):** Every connected graph on $n \ge 2$ satisfies $f(G) \ge \alpha(G) + 1 \ge p(G) + 1$, pruning all $(n, P, B, s)$ slices with $F_{\max} = \lfloor (P + B + s)/2 \rfloor < P + 1$.
3. **Star-forest lower bound:** Fixing an induced bipartite subgraph $X \sqcup Y$ of order $B$ with $|X| = x \ge \lceil B/2 \rceil$ forces $f(G) \ge x + 1$ when $x < B$ (and $f(G) \ge B + 1$ when $x = B < n$). When $x + 1 = F_{\max}$ and $n - x \ge 2$, every pair $\{u, v\} \subseteq V \setminus X$ must induce a cycle inside $X \cup \{u, v\}$.
4. **Even-sum subsumption:** For fixed $(n, P, C, s)$, when $P + B + s$ is odd and $B - 1 \ge P$, `(n, P, B, C, s)` has identical $F_{\max}$ and stricter $b(G) \ge B$, so UNSAT on `(n, P, B - 1, C, s)` subsumes `(n, P, B, C, s)`.

---

## 2. Verification Gates Summary (`make test`)
All 4 core verification gates passed on the final codebase in **30.86s** (`make test`):

| Gate | Scope | Result | Timing |
| :--- | :--- | :--- | :--- |
| **Gate 1: Independent Verifier & Lock** | Pure-stdlib dual-algorithm `verifier/verify_40.py --self-test` ($C_5, K_{3,3}, K_{2,4}$, Petersen) & `chmod 444` (`0o444`) | **PASS** | — |
| **Gate 2: Brute-Force Encoding Soundness** | All **992** non-isomorphic connected graphs ($n = 4..7$: 6, 21, 112, 853); **210** $(n, P, B, s)$ tuples ($s = 0, 1, 2$); **72** Cut-SAT tuples ($n = 5, 6$); positive controls $K_{3,3}$ ($n=6, s=1$) & $K_{2,4}$ ($n=6, s=2$) | **PASS (0 discrepancies)** | 1.33s |
| **Gate 3: Differential C++/Python & ASan/UBSan** | **2,000** random connected graphs ($n = 6..14$) on `build/liboracle40.dylib` + **250** on `build/liboracle40_asan.dylib` + `build/engine_40_tabu_asan` (`n=14..15`) | **PASS (0 discrepancies, 0 ASan/UBSan errors)** | 15.46s |
| **Gate 4: Blocking-Log Replay & DRAT** | Exhaustive UNSAT on $n = 8..11$ (`s = 0`); independent replay of **250,504** blocking clauses (`cut=6,858`, `forest=113,358`, `path_cover=130,288`) + **47** DRAT proof files (`n=8..9`) | **PASS (100% valid)** | 14.03s |

---

## 3. Pilot Frontier Results (`s = 0`)

### 3.1 Exact General CEGAR (`s = 0`, 8 workers unless noted)
- **$n = 8..11$ (`make test` Gate 4, 8 workers):** 100% UNSAT (`0 SAT`, `0 TIMEOUT`).
- **$n = 12$ (`results/cegar_n12_s0.json`, 4 workers, `--timeout 300`):**
  - **84 / 85 slices UNSAT**, **0 SAT**, **1 TIMEOUT** (`480.35s` wall, `1,396.53s` CPU, `542,268` CEGAR iterations).
  - Remaining timed-out slice: `(n=12, P=4, B=6, x=3, F_max=5)` (`8,627` iterations in `301.65s`). Note the tightened slice `(P=4, B=7, x=4, F_max=5)` finished UNSAT.
  - Hardest completed UNSAT slices at $n = 12$: `(6, 8, 4, F_max=7)` (`241.76s`, `54,518` iters), `(5, 7, 4, F_max=6)` (`222.03s`, `24,201` iters), `(4, 8, 4, F_max=6)` (`161.84s`, `15,986` iters), `(6, 8, 5, F_max=7)` (`79.01s`, `31,333` iters).
- **$n = 13$ partial exploration (`task-510`, stopped cleanly per user direction):**
  - 16 / 70 even-sum slices completed before stop: `UNSAT` on `(7, 11, 8)` (`2.74s`), `(9, 11, 8)` (`4.87s`), `(7, 9, 7)` (`8.63s`), `(8, 12, 8)` (`13.46s`), `(6, 10, 7)` (`18.47s`), `(8, 12, 6)` (`90.77s`), `(8, 10, 7)` (`132.72s`), `(7, 11, 7)` (`181.02s`), and `TIMEOUT` at 300s on 5 middle slices (`(6,10,5)`, `(8,10,6)`, `(8,10,5)`, `(7,11,6)`, `(6,10,6)`).

### 3.2 Cut-Constrained SAT (`--cut-sweep`, `s = 0`, 8 workers)
Enforces a vertex cut $S$ of size $C$ ($1 \le C \le \lfloor (n - P) / 2 \rfloor$) separating $V \setminus S$ into $C + P$ components (guaranteeing $p(G) \ge P$ in $O(1)$).

| $n$ | Per-Slice Cap | Total Slices | UNSAT | SAT | TIMEOUT | Total Iterations | CPU Time | Outcome | Result File |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- | :--- |
| **12** | 120s | 235 | **235** | 0 | 0 | 29,738 | 36.06s | **UNSAT (Closed)** | `results/cut_sweep_n12_14_s0.json` |
| **13** | 120s | 330 | **330** | 0 | 0 | 107,364 | 307.50s | **UNSAT (Closed)** | `results/cut_sweep_n12_14_s0.json` |
| **14** | 120s | 476 | **471** | 0 | 5 | 388,428 | 2,280.12s | TIMEOUT_PARTIAL | `results/cut_sweep_n12_14_s0.json` |
| **15** | 5s | 637 | **444** | 0 | 193 | 687,734 | 1,306.88s | TIMEOUT_PARTIAL | `results/cut_sweep_n15_18_s0.json` |
| **16** | 5s | 868 | **474** | 0 | 394 | 1,259,920 | 2,425.84s | TIMEOUT_PARTIAL | `results/cut_sweep_n15_18_s0.json` |
| **17** | 5s | 1,120 | **453** | 0 | 667 | 1,906,887 | 3,797.76s | TIMEOUT_PARTIAL | `results/cut_sweep_n15_18_s0.json` |
| **18** | 5s | 1,464 | **464** | 0 | 1,000 | 2,875,040 | 5,463.44s | TIMEOUT_PARTIAL | `results/cut_sweep_n15_18_s0.json` |

Combined wall times (8 workers): **347.53s** for $n = 12..14$ (`1,041` slices, `1,036` UNSAT, `5` TIMEOUT) and **1,635.95s** for $n = 15..18$ (`4,089` slices, `1,835` UNSAT, `2,254` TIMEOUT). Across all **5,130** Cut-SAT slices ($n = 12 \dots 18$), **0 SAT counterexamples** were found.

---

## 4. C++23 Tabu Search ($n = 14 \dots 32$) & Tight Near-Misses ($s = 1$)

### 4.1 Multi-Threaded Tabu Search (`results/pareto_wow40.json`)
- **Initial deeper sweep (`task-393`):** `96,758` evaluations in `47.52s` (`211` Pareto entries across 17 sizes in `[14, 32]`), minimum non-traceable score `s >= 2`.
- **Full-coverage sweep (`results/pareto_wow40.json`):** `66,176` evaluations in `34.67s` across 8 threads (`155` Pareto entries covering **all 19 vertex counts** $n = 14 \dots 32$).
- **Minimum achieved slack per $n$ ($p \ge 2$):** `score = 2` on $n \in \{14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 28, 29, 30, 31, 32\}$ and `score = 3` on $n \in \{19, 21, 25, 27\}$ (`0` counterexamples, `0` non-traceable `s = 1` graphs).
- Sample tight non-traceable Pareto witnesses (`score = 2`, i.e. $2f = p + b + 2$):
  - $n = 14$: `(p=7, b=13, f=11, m=22)`, `(p=8, b=14, f=12, m=21)`
  - $n = 15$: `(p=5, b=15, f=11, m=27)`, `(p=7, b=15, f=12, m=42)`
  - $n = 16$: `(p=8, b=16, f=13, m=37)`, `(p=7, b=15, f=12, m=38)`
  - $n = 17$: `(p=9, b=17, f=14, m=32)`, `(p=10, b=16, f=14, m=25)`

### 4.2 Tight Near-Miss Scan (`s = 1`, $2f = p + b + 1$)
- **Non-traceable ($p \ge 2$, `results/nearmiss_pge2_n8_11_s1.json`):**
  - $n = 8$: **36/36 UNSAT** (`0.12s` CPU)
  - $n = 9$: **52/52 UNSAT** (`0.98s` CPU)
  - $n = 10$: **75/75 UNSAT** (`14.37s` CPU)
  - $n = 11$ (`--timeout 5`): **82/100 UNSAT**, 18 TIMEOUT, `0 SAT`.
- **Traceable ($p = 1$, `results/nearmiss_p1_n12_16_s1.json`, `1.11s` wall):**
  - **34 SAT witnesses across $n = 12 \dots 16$** achieving exact equality $2 f(G) = p(G) + b(G) + 1$ ($s = 1$).
  - Every witness belongs to the complete multipartite join family $\overline{K_k} \vee \overline{K_k} \vee K_{n - 2k}$ ($1 \le k \le \lfloor n/2 \rfloor$), yielding $p = 1$, $b = 2k$, $f = k + 1$, and $2(k+1) = 1 + 2k + 1$:
    - $n = 12$: `(p=1, b=2k, f=k+1)` for $k = 1 \dots 6$ (including $K_{12}$ at $k=1$ and $K_{6,6}$ at $k=6$)
    - $n = 13$: $k = 1 \dots 6$ (including $K_{6,6,1}$ at $k=6, m=48$)
    - $n = 14$: $k = 1 \dots 7$ (including $K_{7,7}$ at $k=7, m=49$)
    - $n = 15$: $k = 1 \dots 7$ (including $K_{7,7,1}$ at $k=7, m=63$)
    - $n = 16$: $k = 1 \dots 8$ (including $K_{8,8}$ at $k=8, m=64$)

---

## 5. Single-Line Launch Commands for Deeper Runs

- **Close remaining single slice at $n = 12$ (`P=4, B=6, x=3, s=0`):**
  ```sh
  .venv/bin/python src/cegar_40.py --n 12 --P 4 --B 6 --x 3 --slack 0 --out-json results/cegar_n12_P4_B6_x3.json
  ```
- **Run full $n = 13$ (`s = 0`) exact CEGAR with 1800s per-slice cap:**
  ```sh
  .venv/bin/python src/cegar_40.py --n 13 --slack 0 --workers 8 --timeout 1800 --out-json results/cegar_n13_s0.json
  ```
- **Run $n = 14$ (`s = 0`) exact CEGAR with 300s per-slice cap:**
  ```sh
  .venv/bin/python src/cegar_40.py --n 14 --slack 0 --workers 8 --timeout 300 --out-json results/cegar_n14_s0.json
  ```
- **Close remaining 5 Cut-SAT slices at $n = 14$ (`s = 0`) with 600s cap:**
  ```sh
  .venv/bin/python src/cegar_40.py --n 14 --slack 0 --cut-sweep --workers 8 --timeout 600 --out-json results/cut_sweep_n14_deep.json
  ```
- **Deep Cut-SAT sweep on $n = 15 \dots 18$ (`s = 0`) with 120s cap:**
  ```sh
  .venv/bin/python src/cegar_40.py --n-min 15 --n-max 18 --slack 0 --cut-sweep --workers 8 --timeout 120 --out-json results/cut_sweep_n15_18_deep.json
  ```
- **Deep C++23 tabu search across $n = 14 \dots 32$:**
  ```sh
  ./build/engine_40_tabu --n-min 14 --n-max 32 --threads 8 --steps 5000 --restarts 8 --time-limit 600 --python .venv/bin/python --out results/pareto_wow40_deep.json
  ```
