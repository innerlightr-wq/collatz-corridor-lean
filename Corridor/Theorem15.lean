/-
Copyright (c) 2026 Elias De Jesús. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Corridor.Correction
import Corridor.Frontier

/-!
# Theorem 15: the algebraic core, as an explicitly conditional reduction

Theorem 15 of the manuscript combines four ingredients:

1. the exact increment and the repeat identity — **proved** in `Corridor.Correction`;
2. an entropy/counting step forcing a repeat inside the first `T ^ β` states;
3. a rotation estimate giving `-log r ≤ (1+o(1)) (p/T) log (K/3)`;
4. an equidistribution estimate giving `∑ 1/C ≥ (2/log 3 - o(1)) p / K` over a lap.

Steps 2–4 are analytic and are **not** proved here. This file isolates what remains once they
are supplied: the purely algebraic cancellation of the lap length `p`.

`floor_of_repeat` therefore takes the two analytic estimates as hypotheses `H1` and `H2` and
concludes the lower bound on `D a`. It is a *conditional reduction*, not Theorem 15. The
manuscript's constant is recovered by taking `c₁ = (2/ln 3 - o(1))/K` and
`c₂ = (1+o(1)) ln (K/3)`, which gives `D a ≥ (1-o(1)) · 2T / (ln 3 · K · ln (K/3))` and hence,
with `D a ≤ 4x + 1 + a`, the floor `x ≥ (1-o(1)) T / (2 K ln 3 ln (K/3))`.
-/

namespace Corridor

open Finset

/-- If the lower test holds before date `a`, the correction is at most `4x + 1 + a`. -/
theorem Dq_le_of_lower {x a : ℕ} (h : ∀ s, s < a → 1 ≤ Cq x s) :
    Dq x a ≤ 4 * (x : ℚ) + 1 + a := by
  rw [Dq_telescope]
  have hsum : ∑ s ∈ range a, 1 / Cq x s ≤ (a : ℚ) := by
    calc ∑ s ∈ range a, 1 / Cq x s ≤ ∑ _s ∈ range a, (1 : ℚ) := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [div_le_one (Cq_pos x s)]
          exact h s (Finset.mem_range.mp hs)
      _ = (a : ℚ) := by simp
  linarith

/-- **Conditional reduction towards Theorem 15.**

`H1` is the equidistribution input over one lap, `H2` the rotation input. Given a repeat of
length `p > 0`, they force a lower bound on `D a` in which the lap length has cancelled.

This statement assumes `H1` and `H2`; it does **not** prove them. -/
theorem floor_of_repeat {x a p T : ℕ} {c₁ c₂ : ℚ}
    (hp : 0 < p) (hT : 0 < T) (hc₂ : 0 < c₂)
    (hrep : orb x (a + p) = orb x a)
    (H1 : c₁ * p ≤ ∑ i ∈ Ico a (a + p), 1 / Cq x i)
    (H2 : 1 / (Cq x (a + p) / Cq x a) - 1 ≤ c₂ * p / T) :
    c₁ * T / c₂ ≤ Dq x a := by
  have hD : 0 < Dq x a := Dq_pos x a
  have hid := repeat_identity hp hrep
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have hTQ : (0 : ℚ) < T := by exact_mod_cast hT
  -- the lap sum, bounded above using `H2` and below using `H1`
  have hupper : (1 / (Cq x (a + p) / Cq x a) - 1) * Dq x a ≤ (c₂ * p / T) * Dq x a :=
    mul_le_mul_of_nonneg_right H2 hD.le
  have hlower : c₁ * p ≤ (1 / (Cq x (a + p) / Cq x a) - 1) * Dq x a := by rw [hid]; exact H1
  have key : c₁ * p ≤ (c₂ * p / T) * Dq x a := hlower.trans hupper
  -- cancel `p` and clear `T`
  rw [div_le_iff₀ hc₂]
  have h2 : c₁ * p * T ≤ c₂ * p * Dq x a := by
    have := mul_le_mul_of_nonneg_right key hTQ.le
    field_simp at this ⊢
    linarith
  nlinarith [hpQ, hTQ, hD]

/-- The floor on the seed itself, once the correction bound is combined. -/
theorem seed_floor_of_repeat {x a p T : ℕ} {c₁ c₂ : ℚ}
    (hp : 0 < p) (hT : 0 < T) (hc₂ : 0 < c₂)
    (hrep : orb x (a + p) = orb x a)
    (hlow : ∀ s, s < a → 1 ≤ Cq x s)
    (H1 : c₁ * p ≤ ∑ i ∈ Ico a (a + p), 1 / Cq x i)
    (H2 : 1 / (Cq x (a + p) / Cq x a) - 1 ≤ c₂ * p / T) :
    c₁ * T / c₂ ≤ 4 * (x : ℚ) + 1 + a :=
  (floor_of_repeat hp hT hc₂ hrep H1 H2).trans (Dq_le_of_lower hlow)

end Corridor
