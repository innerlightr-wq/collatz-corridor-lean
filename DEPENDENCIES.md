# Dependency record

Pinned exactly; `lake-manifest.json` in this repository is the authoritative record.

| package | pin | source |
|---|---|---|
| Lean toolchain | `leanprover/lean4:v4.34.0` | `lean-toolchain` |
| mathlib4 | `v4.34.0` (rev `5ed296525643`) | leanprover-community |
| **divergence** | **`e56950f73121054f12f6e0af9984f63b87372473`** | `innerlightr-wq/eoc-divergence`, public, Apache-2.0 |

Both dependencies were confirmed reachable without authentication: the `eoc-divergence`
repository and the pinned commit resolve anonymously, as does the mathlib4 `v4.34.0` tag. The
`LICENSE` file at the pinned commit is the complete, unmodified Apache License 2.0 text, and
GitHub's automatic licence detection reports Apache-2.0 for that repository. (An earlier revision
of this file stated that detection reported none; that was incorrect and has been corrected.)

`eoc-divergence` is pinned at the commit named in the project brief and builds cleanly against
the same mathlib revision it already uses, so no incompatible Mathlib revisions are combined.
The three modules it contributes (`Divergence.Basic`, `Divergence.CycleDrift`,
`Divergence.RawMap`) build from source in about 13 seconds on top of a cached mathlib.

## Declarations reused, each verified with `#check`

| declaration | type | used for |
|---|---|---|
| `Divergence.U : ℕ → ℕ` | the shortcut map | `Corridor.orb` |
| `Divergence.oddCount : ℕ → ℕ → ℕ` | parity count | `Corridor.J` |
| `Divergence.oddCount_zero`, `oddCount_succ`, `oddCount_le` | bookkeeping | `J_zero`, `J_succ`, `J_le` |
| `Divergence.two_mul_U_of_even/odd` | `2·U n = n` resp. `3n+1` | `Dq_succ`, both branches |
| `Divergence.U_iter_shift_parity` | prefix parities are `2^N`-periodic | `J_shift`, `survivesR_shift` |
| `Divergence.U_iter_shift_endpoint` | the endpoint shifts by `3^{oddCount}` | `terminal_parity_alternates` |
| `Divergence.raw_aggregate_identity` | `2^N U^[N] n = 3^{oddCount} n + E N n` | `residue_class` |
| `Divergence.E` | the raw carry | `residue_class` |

`Divergence.modEq_of_parityPrefix_eq` was checked and is **not** used: `survivesR_mod` is proved
from `U_iter_shift_parity` directly, which gives the direction actually needed.

## Scope note

`eoc-divergence` and `eoc-lean-verification` concern the **accelerated** map with a one-sided
confinement constraint. An accelerated one-sided theorem does not prove its shortcut two-sided
analogue, and nothing here assumes it does: only the parity and aggregate-identity
infrastructure above is imported, and every corridor statement is proved from scratch in the
`Corridor` namespace.

`eoc-lean-verification` (pinned at `6057a0d519566a32fc4153a8920e93f18d70b064`, Lean
v4.34.0-rc1) was inspected but **not** used as a dependency: its toolchain differs from the
stable v4.34.0 preferred here, and `EOC.realizerCongruence`, `EOC.record_chronology` and
`EOC.rmin_mono` are statements about `rmin` for the accelerated clock, whose corridor analogues
(`R_succ_eq_iff`, `R_mono_depth`) are reproved here directly.
