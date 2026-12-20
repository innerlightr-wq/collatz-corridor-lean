/-
Copyright (c) 2026 Elias De Jesús. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Mathlib.Tactic
import Divergence.RawMap

/-!
# Basic definitions for a Collatz multiplier corridor

This file fixes the objects of the manuscript *Least Realizers and First Exits in Collatz
Multiplier Corridors* (Definition 1).

The shortcut orbit is `Divergence.U` from `innerlightr-wq/eoc-divergence`, pinned at commit
`e56950f7`: `U n = n / 2` for even `n` and `(3n+1)/2` for odd `n`. We reuse its parity
bookkeeping (`oddCount`, the shift lemmas and the aggregate identity) rather than redeveloping
it; everything specific to the corridor is new here.

`C x t = 3 ^ J x t / 2 ^ t` is the multiplier of the paper, and survival through `T` in the
closed corridor `[1, K]` means `1 ≤ C x t ∧ C x t ≤ K` for **every** `t ≤ T`.

Two forms are provided and proved equal on their common domain:

* `SurvivesR K T x` for a real cap `K` — the statement of the paper;
* `Survives A B T x` for a rational cap `A / B`, phrased by the exact integer tests
  `2 ^ t ≤ 3 ^ J` and `B * 3 ^ J ≤ A * 2 ^ t`, which is decidable and so usable in `decide`.

`survivesR_div_iff` is the scope statement: the integer form is the real form **only** at a
rational cap with positive denominator.
-/

namespace Corridor

open Finset

/-- The state after `t` shortcut steps from the seed `x`. -/
def orb (x t : ℕ) : ℕ := Divergence.U^[t] x

@[simp] theorem orb_zero (x : ℕ) : orb x 0 = x := rfl

theorem orb_succ (x t : ℕ) : orb x (t + 1) = Divergence.U (orb x t) :=
  Function.iterate_succ_apply' _ _ _

/-- `J x t` counts the odd inputs among the first `t` shortcut steps from `x`. -/
def J (x t : ℕ) : ℕ := Divergence.oddCount t x

@[simp] theorem J_zero (x : ℕ) : J x 0 = 0 := Divergence.oddCount_zero x

theorem J_succ (x t : ℕ) :
    J x (t + 1) = J x t + (if orb x t % 2 = 1 then 1 else 0) :=
  Divergence.oddCount_succ t x

theorem J_le (x t : ℕ) : J x t ≤ t := Divergence.oddCount_le t x

/-- The multiplier `C_t = 3 ^ {J_t} / 2 ^ t`, as a rational number. -/
def Cq (x t : ℕ) : ℚ := (3 : ℚ) ^ J x t / (2 : ℚ) ^ t

theorem Cq_pos (x t : ℕ) : 0 < Cq x t := by
  unfold Cq; positivity

@[simp] theorem Cq_zero (x : ℕ) : Cq x 0 = 1 := by simp [Cq]

/-- The multiplier as a real number, the form used in the manuscript. -/
noncomputable def C (x t : ℕ) : ℝ := (3 : ℝ) ^ J x t / (2 : ℝ) ^ t

theorem C_pos (x t : ℕ) : 0 < C x t := by unfold C; positivity

@[simp] theorem C_zero (x : ℕ) : C x 0 = 1 := by simp [C]

theorem C_eq_cast (x t : ℕ) : C x t = ((Cq x t : ℚ) : ℝ) := by
  simp [C, Cq]

/-! ## Survival -/

/-- Survival through `T` in the closed corridor `[1, K]`, for a real cap. -/
def SurvivesR (K : ℝ) (T x : ℕ) : Prop := ∀ t ≤ T, 1 ≤ C x t ∧ C x t ≤ K

/-- The exact integer lower test `1 ≤ C_t`. -/
def LowerOK (x t : ℕ) : Prop := 2 ^ t ≤ 3 ^ J x t

/-- The exact integer upper test `C_t ≤ A / B`. -/
def UpperOK (A B x t : ℕ) : Prop := B * 3 ^ J x t ≤ A * 2 ^ t

/-- Survival through `T` in `[1, A / B]`, by exact integer tests. Decidable. -/
def Survives (A B T x : ℕ) : Prop := ∀ t ≤ T, LowerOK x t ∧ UpperOK A B x t

instance (x t : ℕ) : Decidable (LowerOK x t) := by unfold LowerOK; infer_instance
instance (A B x t : ℕ) : Decidable (UpperOK A B x t) := by unfold UpperOK; infer_instance
instance (A B T x : ℕ) : Decidable (Survives A B T x) := by unfold Survives; infer_instance

theorem one_le_C_iff (x t : ℕ) : 1 ≤ C x t ↔ LowerOK x t := by
  unfold C LowerOK
  rw [le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ) ^ t), one_mul]
  constructor
  · intro h
    have : ((2 ^ t : ℕ) : ℝ) ≤ ((3 ^ J x t : ℕ) : ℝ) := by push_cast; exact h
    exact_mod_cast this
  · intro h
    have : ((2 ^ t : ℕ) : ℝ) ≤ ((3 ^ J x t : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; exact this

theorem C_le_div_iff {A B : ℕ} (hB : 0 < B) (x t : ℕ) :
    C x t ≤ (A : ℝ) / B ↔ UpperOK A B x t := by
  unfold C UpperOK
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (2:ℝ) ^ t) (by exact_mod_cast hB : (0:ℝ) < (B:ℝ))]
  constructor
  · intro h
    have : ((B * 3 ^ J x t : ℕ) : ℝ) ≤ ((A * 2 ^ t : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · intro h
    have : ((B * 3 ^ J x t : ℕ) : ℝ) ≤ ((A * 2 ^ t : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; linarith

/-- **Scope statement.** The decidable integer form agrees with the real form exactly at a
rational cap `A / B` with `0 < B`. Nothing here restricts the real theorems to rational caps. -/
theorem survivesR_div_iff {A B : ℕ} (hB : 0 < B) (T x : ℕ) :
    SurvivesR ((A : ℝ) / B) T x ↔ Survives A B T x := by
  unfold SurvivesR Survives
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [one_le_C_iff, C_le_div_iff hB]

/-- Survival is closed under taking prefixes. -/
theorem survivesR_of_le {K : ℝ} {T x : ℕ} (h : SurvivesR K T x) {s : ℕ} (hs : s ≤ T) :
    SurvivesR K s x := fun t ht => h t (ht.trans hs)

theorem survives_of_le {A B T x : ℕ} (h : Survives A B T x) {s : ℕ} (hs : s ≤ T) :
    Survives A B s x := fun t ht => h t (ht.trans hs)

/-- Widening the corridor preserves survival. -/
theorem survivesR_mono {K K' : ℝ} (hK : K ≤ K') {T x : ℕ} (h : SurvivesR K T x) :
    SurvivesR K' T x := fun t ht => ⟨(h t ht).1, (h t ht).2.trans hK⟩

/-- At `t = 0` the test is `1 ≤ K`, so a corridor with `K < 1` is empty. -/
theorem one_le_of_survivesR {K : ℝ} {T x : ℕ} (h : SurvivesR K T x) : 1 ≤ K := by
  have := (h 0 (Nat.zero_le _)).2; simpa using this

end Corridor
