# Theorem-to-paper table

Paper: Elias De Jesús, *Least Realizers and First Exits in Collatz Multiplier Corridors*,
20 December 2026, published as
[Hexagon Math 2612.05015v1](https://hexagonmath.org/2612.05015v1) and archived at
[10.5281/zenodo.25460548](https://doi.org/10.5281/zenodo.25460548) — **the 10-page version**.

**Both records carry the same text.** Their text layers were compared directly and differ only
by Hexagon's own `hexagon:2612.05015v1` stamp line; the sequence of numbered statements
(Definition 1 … Remark 18) and the sequence of displayed equations (1)–(9) are identical. Every
number quoted below therefore refers to either record without ambiguity.

Equations referred to: **(3)** the inclusive swap threshold `K_u = (3/2) C⁰_u`; **(4)** the
inverse parity map; **(5)** the complete residue set; **(6)** the linear floor of Theorem 15;
**(7)** the repeat identity; **(8)** the rotation estimate `−ln r ≤ (1+o(1))(p/T) ln(K/3)`.

Status column: **proved** = complete Lean proof, axioms `propext`, `Classical.choice`,
`Quot.sound` only; **conditional** = proved from hypotheses that are stated but *not* discharged
here; **open** = not formalized.

| paper | Lean declaration | file | status |
|---|---|---|---|
| Def. 1 (corridor, survival) | `Corridor.SurvivesR`, `Corridor.C` | `Basic` | definition |
| Def. 1, decidable integer form | `Corridor.Survives`, `LowerOK`, `UpperOK` | `Basic` | definition |
| Def. 1, scope of the rational form | `Corridor.survivesR_div_iff` | `Basic` | **proved** |
| §3, prefix closure | `Corridor.survivesR_of_le` | `Basic` | **proved** |
| §3, widening the corridor | `Corridor.survivesR_mono` | `Basic` | **proved** |
| §3, `1 ≤ K` is forced | `Corridor.one_le_of_survivesR` | `Basic` | **proved** |
| **Thm. 6**, inversion, seed form | `Corridor.R_le_iff` | `Frontier` | **proved** |
| **Thm. 6**, minimal-width form | `Corridor.R_le_iff_width` | `Frontier` | **proved** |
| **Thm. 6**, first-exit form | `Corridor.R_le_iff_exit` | `Frontier` | **proved** |
| Thm. 6, monotone in `T` | `Corridor.R_mono_depth` | `Frontier` | **proved** |
| Thm. 6, antitone in `K` | `Corridor.R_antitone_width` | `Frontier` | **proved** |
| **Cor. 7**, plateau-end rule | `Corridor.R_succ_eq_iff` | `Frontier` | **proved** |
| **Cor. 8(a)**, witness implication | `Corridor.exit_le_of_floor` | `Frontier` | **proved** (see note 2) |
| **Cor. 8(b)**, witness implication | `Corridor.lt_R_of_no_witness` | `Frontier` | **proved** (see note 2) |
| **Prop. 3 / Rem. 4**, shortcut clock: `T` bits, modulus `2^T` | `Corridor.survivesR_shift`, `Corridor.survivesR_mod` | `Parity` | **proved** |
| **Rem. 4**, the extra terminal bit | `Corridor.terminal_parity_alternates` | `Parity` | **proved** |
| **eq. (4)**, inverse parity map, denominators cleared | `Corridor.residue_class` | `Parity` | **proved** |
| **Prop. 9**, one swap moves one partial count | `Corridor.Jw_swapAt` | `Parity` | **proved** |
| **Prop. 9 / eq. (3)**, threshold `K_u = (3/2) C⁰_u` | `Corridor.swap_new_multiplier` | `Parity` | **proved** |
| **Prop. 9**, exposed last bit, same residue mod `2^T` | `Corridor.exposed_bit_sign` | `Parity` | **proved** |
| **Ex. 14**, `K = 27/8`, `T = 4`: least seed `7` | `Corridor.least_seed_27_8_four` | `Parity` | **proved**, kernel `decide` |
| **Ex. 14**, `K = 3`, `T = 4`: least seed `11` | `Corridor.least_seed_3_four` | `Parity` | **proved**, kernel `decide` |
| **Thm. 15**, exact increment `D(t+1) − D(t) = 1/C(t)` | `Corridor.Dq_succ_sub` | `Correction` | **proved** |
| **Thm. 15**, uniform successor form | `Corridor.Dq_succ` | `Correction` | **proved** |
| **Thm. 15**, telescoping | `Corridor.Dq_telescope`, `Corridor.Dq_sub_Ico` | `Correction` | **proved** |
| **Thm. 15 / eq. (7)**, repeat identity | `Corridor.repeat_identity` | `Correction` | **proved** |
| **Thm. 15**, a repeat forces `0 < r < 1` | `Corridor.repeat_ratio_pos`, `Corridor.repeat_ratio_lt_one` | `Correction` | **proved** |
| **Thm. 15**, `D_a ≤ 4x + 1 + a` | `Corridor.Dq_le_of_lower` | `Theorem15` | **proved** |
| **Thm. 15 / eq. (6)**, cancellation of the lap length | `Corridor.floor_of_repeat` | `Theorem15` | **conditional**, see note 3 |
| **Thm. 15 / eq. (6)**, the seed floor | `Corridor.seed_floor_of_repeat` | `Theorem15` | **conditional**, see note 3 |

## Notes on the statements as formalized

**1. Nonemptiness hypotheses.** `Corridor.R K T` is `sInf` of the set of positive surviving
seeds, taken in `ℕ`, so it is `0` when that set is empty; the `0` plays the role of the paper's
`+∞` sentinel in Definition 1. Every declaration whose meaning needs a genuine minimum therefore
carries `(survSet K T).Nonempty` as an explicit hypothesis — `R_le_iff`, `R_le_iff_width`,
`R_le_iff_exit`, `R_succ_eq_iff` (which needs it at both `T` and `T+1`), `R_mono_depth`,
`R_antitone_width`, `exit_le_of_floor` and `lt_R_of_no_witness`. Nonemptiness for `3 ≤ K` is
**not** proved here; it is open target 1 below.

**2. Corollary 8.** The two declarations implement the **witness implications** only:
`exit_le_of_floor` carries an exponential lower bound on `R K T` across to a bound on any `X`
admitting a surviving witness, and `lt_R_of_no_witness` turns the absence of a witness into
`X < R K T`. The logarithmic estimates, the choice `T = ⌊log_λ(X/c)⌋ + 1` in part (a), and the
integer rounding in part (b) are carried out in the manuscript and are **not** formalized.

**3. Theorem 15 is a conditional reduction.** `floor_of_repeat` assumes, as hypotheses `H1` and
`H2`, the lap estimate `c₁·p ≤ ∑_{i ∈ [a,a+p)} 1/C i` and the rotation estimate
`1/r − 1 ≤ c₂·p/T` of equation (8), together with a repeat `orb x (a+p) = orb x a` and `p > 0`,
and concludes `c₁·T/c₂ ≤ D a`. `seed_floor_of_repeat` adds `∀ s < a, 1 ≤ C s` and concludes
`c₁·T/c₂ ≤ 4x + 1 + a`. **Neither is Theorem 15**, and neither should be described as such: the
entropy step forcing a repeat, the rotation estimate and the equidistribution estimate are all
assumed, not proved. Corollary 16 is not formalized at all.

## Open targets

1. **Nonemptiness of `survSet K T` for `3 ≤ K`.** Needs the critical word and its extendability.
2. **The entropy step** of Theorem 15: a surviving seed of size `O(T)` repeats within `T^β` for
   `β > H₂(log₃2)`.
3. **The rotation estimate**, equation (8) — the content of hypothesis `H2`.
4. **The equidistribution estimate** `∑ 1/C ≥ (2/ln 3 − o(1)) p/K` over a lap — hypothesis `H1`.
5. **Theorem 10**, the complete residue set of equation (5) and its `2^j` count, and
   **Proposition 12**, the site density `log₃(K/3)`. `Jw_swapAt` and `swap_new_multiplier` are
   the combinatorial core; what is missing is `Divergence.E` in explicit summed form.
6. **Theorem 13(a) and 13(c)** at the level of the critical word. 13(b) is covered by
   `R_succ_eq_iff`.
7. **Corollary 16**, downstream of 2–4.
8. **Remark 18**, the window count `2^{wk+o(k)}` of equation (9). The paper deliberately does
   not claim the sharper `O(k)2^{wk}`, and neither should any formalization.

Items 2–4 are analytic; 1, 5, 6 and 8 are combinatorial and are the natural next targets.

## No claim of coverage

This repository formalizes the algebraic and modular layer only. It does **not** formalize
Theorem 15 and makes no claim that the paper is verified. The Python checks and finite numerical
tables in the paper's computational supplement are evidence about finite ranges and are not
proofs of general statements.
