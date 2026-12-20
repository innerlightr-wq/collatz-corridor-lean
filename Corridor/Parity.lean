/-
Copyright (c) 2026 Elias De Jesús. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Corridor.Basic

/-!
# Parity, the residue class, and adjacent swaps

Proposition 3, Remark 4 and Proposition 9 of the manuscript.

* `survivesR_shift` / `survivesR_mod`: the corridor test is a condition on `x mod 2 ^ T` only.
  This is the shortcut clock: `T` input bits, modulus `2 ^ T`.
* `terminal_parity_alternates`: the parity of the state **at** date `T` is *not* determined by
  those `T` bits — it flips when the seed moves by `2 ^ T`. This is the extra terminal bit that
  separates the two clocks, and the reason an exact accelerated valuation word of length `N`
  needs the modulus `2 ^ (S_N + 1)` rather than `2 ^ (S_N)`.
* `residue_class`: the inverse parity map with denominators cleared.
* `Jw_swapAt` and `swap_new_multiplier`: one adjacent `01 → 10` swap raises the partial count at
  the single date `u+1` and nowhere else, so the new multiplier there is `(3/2) C⁰_u`, which is
  the inclusive threshold `K_u`.
-/

namespace Corridor

open Finset

/-! ## 1. The shortcut clock: `T` bits, modulus `2 ^ T` -/

theorem J_shift (x r T t : ℕ) (ht : t ≤ T) : J (x + r * 2 ^ T) t = J x t := by
  unfold J Divergence.oddCount Divergence.parityPrefix
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hjT : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) ht
  rw [Divergence.U_iter_shift_parity x r T hjT]

theorem C_shift (x r T t : ℕ) (ht : t ≤ T) : C (x + r * 2 ^ T) t = C x t := by
  unfold C; rw [J_shift x r T t ht]

/-- Survival through `T` depends on the seed only through `x mod 2 ^ T`. -/
theorem survivesR_shift (K : ℝ) (T x r : ℕ) :
    SurvivesR K T (x + r * 2 ^ T) ↔ SurvivesR K T x := by
  unfold SurvivesR
  exact forall_congr' fun t => forall_congr' fun ht => by rw [C_shift x r T t ht]

theorem survivesR_mod_self (K : ℝ) (T x : ℕ) :
    SurvivesR K T (x % 2 ^ T) ↔ SurvivesR K T x := by
  have h := survivesR_shift K T (x % 2 ^ T) (x / 2 ^ T)
  rw [Nat.mod_add_div'] at h
  exact h.symm

theorem survivesR_mod (K : ℝ) (T x y : ℕ) (h : x ≡ y [MOD 2 ^ T]) :
    SurvivesR K T x ↔ SurvivesR K T y := by
  rw [← survivesR_mod_self K T x, ← survivesR_mod_self K T y,
    show x % 2 ^ T = y % 2 ^ T from h]

/-! ## 2. The extra terminal bit -/

/-- **The two clocks are different.** Moving the seed by `2 ^ T` leaves all `T` prescribed input
bits alone (`survivesR_shift`) but **flips** the parity of the state at date `T`. Prescribing that
parity as well is one extra bit, which is why an exact accelerated word of length `N` cuts the
class modulo `2 ^ (S_N)` in half, to a class modulo `2 ^ (S_N + 1)`. -/
theorem terminal_parity_alternates (x T : ℕ) :
    orb (x + 2 ^ T) T % 2 ≠ orb x T % 2 := by
  have h := Divergence.U_iter_shift_endpoint x 1 T
  rw [one_mul] at h
  have h3 : 3 ^ Divergence.oddCount T x % 2 = 1 := by
    rw [Nat.pow_mod]; simp
  unfold orb
  rw [h]
  omega

/-- **The inverse parity map, denominators cleared.** This is equation (4) of the manuscript
in the form that avoids inverting `3` in `ZMod (2 ^ T)`. -/
theorem residue_class (x T : ℕ) :
    (3 : ZMod (2 ^ T)) ^ J x T * (x : ZMod (2 ^ T)) + (Divergence.E T x : ZMod (2 ^ T)) = 0 := by
  have h := Divergence.raw_aggregate_identity T x
  have hz : ((2 ^ T * Divergence.U^[T] x : ℕ) : ZMod (2 ^ T)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [h] at hz
  push_cast at hz
  simpa [J] using hz

/-! ## 3. Adjacent swaps at the word level -/

/-- The partial count of ones of a binary word. -/
def Jw (w : ℕ → Bool) (t : ℕ) : ℕ := ∑ i ∈ range t, (if w i then 1 else 0)

@[simp] theorem Jw_zero (w : ℕ → Bool) : Jw w 0 = 0 := by simp [Jw]

theorem Jw_succ (w : ℕ → Bool) (t : ℕ) :
    Jw w (t + 1) = Jw w t + (if w t then 1 else 0) := Finset.sum_range_succ _ _

/-- Replace the pair `01` at positions `(u, u+1)` by `10`. -/
def swapAt (u : ℕ) (w : ℕ → Bool) : ℕ → Bool :=
  fun i => if i = u then true else if i = u + 1 then false else w i

/-- **One swap moves exactly one partial count.** The count at date `u+1` goes up by one and
every other partial count is unchanged. -/
theorem Jw_swapAt (u : ℕ) (w : ℕ → Bool) (h0 : w u = false) (h1 : w (u + 1) = true) (t : ℕ) :
    Jw (swapAt u w) t = Jw w t + (if t = u + 1 then 1 else 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Jw_succ, Jw_succ, ih]
      rcases eq_or_ne t u with rfl | htu
      · simp [swapAt, h0]
      · rcases eq_or_ne t (u + 1) with rfl | htu1
        · simp [swapAt, h1]
        · have hs : swapAt u w t = w t := by simp [swapAt, htu, htu1]
          have e1 : t + 1 ≠ u + 1 := by omega
          rw [hs]
          rw [if_neg htu1, if_neg e1]
          ring

/-- **The inclusive threshold.** With `C⁰_u = 3 ^ {J_u} / 2 ^ u` the swapped word has multiplier
`(3/2) C⁰_u` at date `u+1`; this is `K_u` of Proposition 9. -/
theorem swap_new_multiplier (u : ℕ) (w : ℕ → Bool) (h0 : w u = false) (h1 : w (u + 1) = true) :
    (3 : ℚ) ^ Jw (swapAt u w) (u + 1) / 2 ^ (u + 1)
      = (3 / 2) * ((3 : ℚ) ^ Jw w u / 2 ^ u) := by
  have hJ : Jw w (u + 1) = Jw w u := by rw [Jw_succ, h0]; simp
  have hite : (if u + 1 = u + 1 then 1 else 0) = 1 := by simp
  rw [Jw_swapAt u w h0 h1, hJ, hite, pow_succ, pow_succ]
  field_simp

/-- **The exposed last bit.** At `u = T - 1` only the first bit of the pair lies inside the
window, so the modular change carries the opposite sign — and that is the *same* residue
modulo `2 ^ T`, because `2 ^ T` divides `2 · 2 ^ (T-1)`. -/
theorem exposed_bit_sign (T : ℕ) (hT : 0 < T) (m : ZMod (2 ^ T)) :
    (2 : ZMod (2 ^ T)) ^ (T - 1) * m = -((2 : ZMod (2 ^ T)) ^ (T - 1) * m) := by
  have h : (2 : ZMod (2 ^ T)) ^ T = 0 := by
    have h2 : ((2 ^ T : ℕ) : ZMod (2 ^ T)) = 0 := ZMod.natCast_self _
    push_cast at h2; exact h2
  refine eq_neg_of_add_eq_zero_left ?_
  have h2 : (2 : ZMod (2 ^ T)) ^ (T - 1) + (2 : ZMod (2 ^ T)) ^ (T - 1)
      = (2 : ZMod (2 ^ T)) ^ T := by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  calc (2 : ZMod (2 ^ T)) ^ (T - 1) * m + (2 : ZMod (2 ^ T)) ^ (T - 1) * m
      = ((2 : ZMod (2 ^ T)) ^ (T - 1) + (2 : ZMod (2 ^ T)) ^ (T - 1)) * m := by ring
    _ = (2 : ZMod (2 ^ T)) ^ T * m := by rw [h2]
    _ = 0 := by rw [h, zero_mul]

/-! ## 4. Exact regression tests (Example 14 of the manuscript) -/

/-- At `K = 27/8` and `T = 4` the least surviving seed is `7`. -/
theorem least_seed_27_8_four : Survives 27 8 4 7 ∧ ∀ x < 7, 0 < x → ¬ Survives 27 8 4 x := by
  constructor
  · decide
  · decide

/-- At `K = 3` and `T = 4` the least surviving seed is `11`; the drop to `7` happens exactly at
the threshold `27/8`. -/
theorem least_seed_3_four : Survives 3 1 4 11 ∧ ∀ x < 11, 0 < x → ¬ Survives 3 1 4 x := by
  constructor
  · decide
  · decide

/-- The modular increment of the example: `4 · 3⁻³ ≡ 12 (mod 16)`, and `11 + 12 ≡ 7`. -/
theorem swap_increment_example : (27 * 12) % 16 = 4 % 16 ∧ (11 + 12) % 16 = 7 := by decide

end Corridor
