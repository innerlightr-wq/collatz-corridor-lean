# Theorem-to-paper table

Manuscript: *Least Realizers and First Exits in Collatz Multiplier Corridors*, E. De Jesús,
9 pages, December 2026. Numbering is that of the final draft.

Status: **proved** = full Lean proof, axioms `propext, Classical.choice, Quot.sound` only;
**conditional** = proved from explicitly stated hypotheses that are *not* discharged here;
**open** = not formalized.

| paper | Lean declaration | file | status |
|---|---|---|---|
| Def. 1 (corridor, survival) | `Corridor.SurvivesR`, `Corridor.C` | `Basic` | definition |
| Def. 1, decidable integer form | `Corridor.Survives`, `Corridor.LowerOK`, `Corridor.UpperOK` | `Basic` | definition |
| Def. 1, scope of the rational form | `Corridor.survivesR_div_iff` | `Basic` | **proved** |
| §3, prefix closure | `Corridor.survivesR_of_le` | `Basic` | **proved** |
| §3, widening | `Corridor.survivesR_mono` | `Basic` | **proved** |
| §3, `K ≥ 1` is forced | `Corridor.one_le_of_survivesR` | `Basic` | **proved** |
| **Thm. 6**, inversion (i)⇔(ii) | `Corridor.R_le_iff` | `Frontier` | **proved** |
| **Thm. 6**, inversion (i)⇔(iii) | `Corridor.R_le_iff_width` | `Frontier` | **proved** |
| **Thm. 6**, first-exit form | `Corridor.R_le_iff_exit` | `Frontier` | **proved** |
| Thm. 6, monotonicity in `T` | `Corridor.R_mono_depth` | `Frontier` | **proved** |
| Thm. 6, monotonicity in `K` | `Corridor.R_antitone_width` | `Frontier` | **proved** |
| **Cor. 7**, plateau-end rule | `Corridor.R_succ_eq_iff` | `Frontier` | **proved** |
| **Cor. 8(a)**, floor ⇒ exit bound | `Corridor.exit_le_of_floor` | `Frontier` | **proved** |
| **Cor. 8(b)**, exit bound ⇒ floor | `Corridor.lt_R_of_no_witness` | `Frontier` | **proved** |
| **Prop. 3 / Rem. 4**, shortcut clock: `T` bits, modulus `2^T` | `Corridor.survivesR_shift`, `Corridor.survivesR_mod` | `Parity` | **proved** |
| **Rem. 4**, the extra terminal bit | `Corridor.terminal_parity_alternates` | `Parity` | **proved** |
| **Prop. 9 / eq. (4)**, inverse parity map (denominators cleared) | `Corridor.residue_class` | `Parity` | **proved** |
| **Prop. 9**, one swap moves one partial count | `Corridor.Jw_swapAt` | `Parity` | **proved** |
| **Prop. 9**, threshold `K_u = (3/2) C⁰_u` | `Corridor.swap_new_multiplier` | `Parity` | **proved** |
| **Prop. 9**, exposed last bit, same residue mod `2^T` | `Corridor.exposed_bit_sign` | `Parity` | **proved** |
| **Ex. 14**, `K = 27/8`, `T = 4`: least seed `7` | `Corridor.least_seed_27_8_four` | `Parity` | **proved** (`decide`) |
| **Ex. 14**, `K = 3`, `T = 4`: least seed `11` | `Corridor.least_seed_3_four` | `Parity` | **proved** (`decide`) |
| **Thm. 15**, exact increment `D(t+1)−D(t) = 1/C(t)` | `Corridor.Dq_succ_sub` | `Correction` | **proved** |
| **Thm. 15**, uniform successor form | `Corridor.Dq_succ` | `Correction` | **proved** |
| **Thm. 15**, telescoping | `Corridor.Dq_telescope`, `Corridor.Dq_sub_Ico` | `Correction` | **proved** |
| **Thm. 15**, repeat identity `(1/r−1)D_a = Σ 1/C_i` | `Corridor.repeat_identity` | `Correction` | **proved** |
| **Thm. 15**, a repeat forces `0 < r < 1` | `Corridor.repeat_ratio_pos`, `Corridor.repeat_ratio_lt_one` | `Correction` | **proved** |
| **Thm. 15**, `D_a ≤ 4x+1+a` | `Corridor.Dq_le_of_lower` | `Theorem15` | **proved** |
| **Thm. 15**, cancellation of the lap length | `Corridor.floor_of_repeat` | `Theorem15` | **conditional** on `H1`, `H2` |
| **Thm. 15**, the seed floor | `Corridor.seed_floor_of_repeat` | `Theorem15` | **conditional** on `H1`, `H2` |

## Not formalized (unfinished targets)

1. **Nonemptiness of `survSet K T` for `3 ≤ K`.** Every `Frontier` theorem needing a genuine
   minimum carries `(survSet K T).Nonempty` as a hypothesis. Discharging it needs the critical
   word and its extendability.
2. **The entropy step** of Theorem 15 (hypothesis behind `H1`'s applicability): a surviving seed
   of size `O(T)` repeats within `T^β`, `β > H₂(log₃2)`.
3. **The rotation estimate** `−log r ≤ (1+o(1))(p/T) log(K/3)` — the content of `H2`.
4. **The equidistribution estimate** `Σ 1/C ≥ (2/log 3 − o(1)) p/K` over a lap — the content
   of `H1`.
5. **Theorem 10** (the complete residue set `ξ + Σ 2^u 3^{−(J⁰_u+1)}` and the `2^j` count) and
   **Prop. 12** (site density `log₃(K/3)`). `Jw_swapAt` and `swap_new_multiplier` are the
   combinatorial core; the residue bookkeeping needs `E` in explicit summed form.
6. **Theorem 13(a),(c)** (free-site hold and the local identity `R_{K_u}(u+1) = R_{K_u^-}(u)`)
   at the level of the critical word. `R_succ_eq_iff` covers 13(b).
7. **Cor. 16** (exit-time corollary of Theorem 15), which is downstream of 2–4.

Items 2–4 are analytic; items 1, 5 and 6 are combinatorial and are the natural next targets.

## No claim of coverage

This repository formalizes the algebraic and modular layer of the manuscript. It does **not**
formalize Theorem 15 and makes no claim that the paper is verified. Python checks and finite
numerical tables in the paper's companion are evidence about finite ranges only and are not
proofs of general statements.
