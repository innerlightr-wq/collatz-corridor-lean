# collatz-corridor-lean

[![build](https://github.com/innerlightr-wq/collatz-corridor-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/innerlightr-wq/collatz-corridor-lean/actions/workflows/build.yml)
[![Hexagon Math](https://img.shields.io/badge/Hexagon%20Math-2612.05015v1-1f6feb)](https://hexagonmath.org/2612.05015v1)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25460548-blue)](https://doi.org/10.5281/zenodo.25460548)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A **partial Lean 4 formalization** of the algebraic and modular layer of

> Elias De Jesús, *Least Realizers and First Exits in Collatz Multiplier Corridors*,
> 20 December 2026.
> **[Hexagon Math 2612.05015v1](https://hexagonmath.org/2612.05015v1)** ·
> **[doi:10.5281/zenodo.25460548](https://doi.org/10.5281/zenodo.25460548)** ·
> ORCID [0009-0007-0190-9143](https://orcid.org/0009-0007-0190-9143).

The paper is published in two places with the same content: the versioned Hexagon Math record
and the Zenodo archive, whose DOI is the **paper DOI**. Their statement and equation numbering
agree, so the mapping in [`THEOREMS.md`](THEOREMS.md) applies to either. This repository has no
DOI of its own and none is claimed.

```bibtex
@misc{dejesus2026corridors,
  author    = {De Jes\'us, Elias},
  title     = {Least Realizers and First Exits in Collatz Multiplier Corridors},
  year      = {2026},
  month     = dec,
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25460548},
  note      = {Hexagon Math 2612.05015v1,
               \url{https://hexagonmath.org/2612.05015v1}}
}
```

## The setting

For the shortcut Collatz map `U n = n/2` (even), `(3n+1)/2` (odd), let `J x t` count the odd
inputs among the first `t` steps and `C x t = 3^(J x t) / 2^t`. A positive seed **survives
through `T`** in the closed corridor `[1,K]` when `1 ≤ C x t ≤ K` for every `t ≤ T`, and
`R K T` is the least such seed.

## What is formalized

Thirty-one declarations, every one depending on `propext`, `Classical.choice` and `Quot.sound`
and on nothing else. The substantive ones:

* **The inversion (Theorem 6).** `R K T ≤ X` exactly when some positive seed `≤ X` survives
  through `T`, in its seed, first-exit and minimal-width forms, with the plateau-end rule
  (Corollary 7).
* **The exact increment.** With `D t = (4 x_t + 1)/C t`, `D (t+1) − D t = 1 / C t` on **both**
  branches of the map, so `D` telescopes.
* **The repeat identity, equation (7).** If `x (a+p) = x a` with `p > 0` then, writing
  `r = C (a+p) / C a`, `(1/r − 1) · D a = ∑_{i ∈ [a, a+p)} 1 / C i`, and therefore `0 < r < 1`.
* **The two clocks.** Survival through `T` depends only on `x mod 2^T`, while the parity of the
  state *at* date `T` flips when the seed moves by `2^T` — the extra terminal bit behind the
  modulus `2^(S_N+1)` for an exact accelerated valuation word.
* **The inverse parity map, equation (4),** with denominators cleared.
* **Adjacent swaps.** One `01 → 10` swap raises the partial count at the single date `u+1` and
  nowhere else, so the new multiplier there is `(3/2) C⁰_u`: the inclusive threshold `K_u` of
  equation (3).
* **Exact regression tests** by kernel `decide`: at `K = 27/8`, `T = 4` the least surviving seed
  is `7`; at `K = 3`, `T = 4` it is `11`.

[`THEOREMS.md`](THEOREMS.md) maps every declaration to a numbered statement of the published
paper and lists the open targets. [`DEPENDENCIES.md`](DEPENDENCIES.md) records the pins and the
declarations reused from upstream.

## What is **not** formalized

**Theorem 15 of the paper — the linear floor, equation (6) — is not proved here.**
`Corridor.floor_of_repeat` is an explicitly conditional reduction: it takes the equidistribution
estimate and the rotation estimate (8) as hypotheses and derives the cancellation of the lap
length. Corollary 16 and the full asymptotic argument remain outside the formalization, as do
the logarithmic estimates and integer rounding of Corollary 8, which are carried out in the
manuscript. The frontier statements carry explicit nonemptiness hypotheses; see `THEOREMS.md`.

## Build

Requires [elan](https://github.com/leanprover/elan). From a clean checkout:

```sh
lake exe cache get      # mathlib4 oleans
lake build              # builds Corridor and the pinned eoc-divergence modules
lake env lean AxiomCheck.lean
```

The last command prints the axiom dependencies of every claimed theorem. A clean run shows only
`propext`, `Classical.choice` and `Quot.sound`, and no `sorryAx`, `Lean.ofReduceBool` or custom
axiom. CI runs all three and fails if any proof hole appears in the sources or in the audit.

## Scope

This repository is a validation effort, not a verification claim, and it covers only part of the
paper. It does not establish the Collatz conjecture, **makes no claim to have excluded
unrestricted divergence**, and says nothing about the physical descent of a trajectory below its
seed: the corridor constrains the multiplier `3^J / 2^t`, which is a different object from the
ratio of the state to the seed.

## Licence

Licensed under the **Apache License 2.0**. See [`LICENSE`](LICENSE) for the full text and
[`NOTICE`](NOTICE) for the copyright and third-party attribution.

    Copyright 2026 Elias De Jesús

This matches the licence of the upstream dependency
[`innerlightr-wq/eoc-divergence`](https://github.com/innerlightr-wq/eoc-divergence), pinned at
commit `e56950f73121054f12f6e0af9984f63b87372473`. The licensing of third-party material —
`eoc-divergence` and `mathlib4`, both Apache-2.0 — is unchanged; see [`DEPENDENCIES.md`](DEPENDENCIES.md).

The licence covers the original software and Lean formalization in this repository. It does **not**
apply to the accompanying paper, whose terms are set by its own publication record
([Hexagon Math 2612.05015v1](https://hexagonmath.org/2612.05015v1),
[doi:10.5281/zenodo.25460548](https://doi.org/10.5281/zenodo.25460548)).
