# A395008 squarefree integration

The exported theorem `A395008Squarefree.exact_two_mod_three` has just four premises on the natural number n. It assumes 1258 < n, Squarefree n, n % 8 ≠ 7 and n % 3 = 2. It constructs the ordered triple with the exact width inequality in the proposed H1. The integrated theorem supplies the actual Gauss–Legendre proof internally.

The sources compiled under Lean 4.33.1 with Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The original published declarations through `threeSquaresNat` are preserved byte for byte, including their author and license information. The imports were narrowed and the source divided at an existing namespace boundary for a bounded-memory build. The upstream file also contains a final alias for a different OEIS problem. The complete upstream file is included for comparison. [Merged venue source](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a275675.R1.H1.lean)

From a checkout of the pinned Mathlib commit with its build cache installed, run `lake env bash /path/to/replay.sh`. The script verifies the original Git blob, compiles the four proof modules into a fresh directory, runs a separate exact-type and axiom audit, and runs Lean's kernel checker on the integration module. The stored log records the original build and its sampled process memory. All completed launches stayed below 4 GB.
