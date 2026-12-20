# collatz-corridor-lean

Lean 4 validation of the algebraic and modular layer of

> E. De Jesús, *Least Realizers and First Exits in Collatz Multiplier Corridors* (December 2026).

For the shortcut Collatz map `U n = n/2` (even), `(3n+1)/2` (odd), let `J x t` count the odd
inputs among the first `t` steps and `C x t = 3^(J x t) / 2^t`. A positive seed **survives
through `T`** in the closed corridor `[1,K]` when `1 ≤ C x t ≤ K` for every `t ≤ T`;
`R K T` is the least such seed.

## What is proved here

Thirty-one declarations, all with axioms `propext, Classical.choice, Quot.sound` only. The
highlights:

* **The inversion** `R K T ≤ X ↔ ∃ x ≤ X positive surviving through T`, in its seed, first-exit
  and minimal-width forms, with the plateau-end rule and the transfer in both directions.
* **The exact increment.** With `D t = (4 x_t + 1)/C t`, `D (t+1) − D t = 1 / C t` on **both**
  branches of the map, so `D` telescopes.
* **The repeat identity.** If `x (a+p) = x a` with `p > 0` then, with `r = C (a+p) / C a`,
  `(1/r − 1) · D a = ∑_{i ∈ [a, a+p)} 1 / C i`, and therefore `0 < r < 1`.
* **The two clocks.** Survival through `T` depends only on `x mod 2^T`, while the parity of the
  state *at* date `T` flips when the seed moves by `2^T` — the extra terminal bit that forces
  the modulus `2^(S_N+1)` for an exact accelerated valuation word.
* **Adjacent swaps.** One `01 → 10` swap raises the partial count at the single date `u+1` and
  nowhere else, so the new multiplier there is `(3/2) C⁰_u`: the inclusive threshold `K_u`.
* **Exact regression tests** by `decide`: at `K = 27/8`, `T = 4` the least surviving seed is
  `7`; at `K = 3`, `T = 4` it is `11`.

`THEOREMS.md` maps every declaration to a numbered statement of the paper and lists the
unfinished targets. `DEPENDENCIES.md` records the pins.

**Theorem 15 of the paper is not proved here.** `Corridor.floor_of_repeat` is an explicitly
conditional reduction: it assumes the equidistribution and rotation estimates as hypotheses and
derives the cancellation of the lap length. This is not a proof of Theorem 15 and is not
presented as one.

## Build

Requires [elan](https://github.com/leanprover/elan). From a clean checkout:

```sh
lake exe cache get      # mathlib4 oleans
lake build              # builds Corridor and the pinned eoc-divergence modules
lake env lean AxiomCheck.lean
```

The last command prints the axiom dependencies of every claimed theorem. A clean run shows only
`propext`, `Classical.choice` and `Quot.sound`, and no `sorryAx`, `Lean.ofReduceBool` or custom
axiom. CI runs all three and fails if any proof hole appears.

## Scope

This repository is a validation effort, not a verification claim. It does not establish the
Collatz conjecture, does not exclude divergent orbits, and says nothing about the physical
descent of a trajectory below its seed: the corridor is a condition on the multiplier
`3^J / 2^t`, which is a different object from the ratio of the state to the seed.

Licence: Apache-2.0 **as a proposal**, matching the upstream `eoc-divergence`, pending the
author's decision. No DOI is claimed; no release has been made.
