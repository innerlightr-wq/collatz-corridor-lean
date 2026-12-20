/-
Copyright (c) 2026 Elias De Jesús. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Corridor.Basic

/-!
# The least surviving seed and the inversion

Theorem 6, Corollary 7 and Corollary 8 of the manuscript.

`R K T` is the least **positive** seed surviving through `T` in `[1,K]`, taken as `sInf` on `ℕ`,
so it is `0` when no such seed exists. Every statement that needs a genuine minimum carries the
nonemptiness hypothesis `(survSet K T).Nonempty` explicitly; nonemptiness for `3 ≤ K` is *not*
proved here and is listed as an open target.

`firstExitGT K x T` says the first exit time exceeds `T`; by `C_zero` it is literally the same
predicate as survival once `1 ≤ K`.
-/

namespace Corridor

open Finset

/-- The set of positive seeds surviving through `T` in `[1,K]`. -/
def survSet (K : ℝ) (T : ℕ) : Set ℕ := {x | 0 < x ∧ SurvivesR K T x}

/-- The least positive surviving seed; `0` if there is none. -/
noncomputable def R (K : ℝ) (T : ℕ) : ℕ := sInf (survSet K T)

theorem survSet_antitone_depth {K : ℝ} {T : ℕ} : survSet K (T + 1) ⊆ survSet K T :=
  fun _ hx => ⟨hx.1, survivesR_of_le hx.2 (Nat.le_succ T)⟩

theorem survSet_mono_width {K K' : ℝ} (h : K ≤ K') {T : ℕ} : survSet K T ⊆ survSet K' T :=
  fun _ hx => ⟨hx.1, survivesR_mono h hx.2⟩

theorem R_mem {K : ℝ} {T : ℕ} (h : (survSet K T).Nonempty) : R K T ∈ survSet K T :=
  Nat.sInf_mem h

theorem R_pos {K : ℝ} {T : ℕ} (h : (survSet K T).Nonempty) : 0 < R K T := (R_mem h).1

theorem R_survives {K : ℝ} {T : ℕ} (h : (survSet K T).Nonempty) : SurvivesR K T (R K T) :=
  (R_mem h).2

/-- **Theorem 6, the inversion.** `R K T ≤ X` exactly when some positive seed `≤ X` survives
through `T`, and exactly when some positive seed `≤ X` passes the lower test at every date and
has all its multipliers `≤ K` — the minimal attained width is `≤ K`. -/
theorem R_le_iff {K : ℝ} {T X : ℕ} (hne : (survSet K T).Nonempty) :
    R K T ≤ X ↔ ∃ x, 0 < x ∧ x ≤ X ∧ SurvivesR K T x := by
  constructor
  · intro h
    exact ⟨R K T, R_pos hne, h, R_survives hne⟩
  · rintro ⟨x, hx0, hxX, hxs⟩
    exact le_trans (Nat.sInf_le ⟨hx0, hxs⟩) hxX

/-- The third face of the inversion, written out: the minimum attained width is `≤ K`. -/
theorem R_le_iff_width {K : ℝ} {T X : ℕ} (hne : (survSet K T).Nonempty) :
    R K T ≤ X ↔ ∃ x, 0 < x ∧ x ≤ X ∧ (∀ t ≤ T, 1 ≤ C x t) ∧ (∀ t ≤ T, C x t ≤ K) := by
  rw [R_le_iff hne]
  constructor
  · rintro ⟨x, h0, hX, hs⟩
    exact ⟨x, h0, hX, fun t ht => (hs t ht).1, fun t ht => (hs t ht).2⟩
  · rintro ⟨x, h0, hX, hlo, hhi⟩
    exact ⟨x, h0, hX, fun t ht => ⟨hlo t ht, hhi t ht⟩⟩

/-- The first exit time exceeds `T`. -/
def firstExitGT (K : ℝ) (x T : ℕ) : Prop := ∀ t, 1 ≤ t → t ≤ T → 1 ≤ C x t ∧ C x t ≤ K

/-- With `1 ≤ K` the date `t = 0` is automatic, so "first exit after `T`" is survival. -/
theorem firstExitGT_iff {K : ℝ} (hK : 1 ≤ K) (x T : ℕ) :
    firstExitGT K x T ↔ SurvivesR K T x := by
  constructor
  · intro h t ht
    rcases Nat.eq_zero_or_pos t with rfl | h1
    · simpa using hK
    · exact h t h1 ht
  · intro h t _ ht; exact h t ht

/-- **Theorem 6 in first-exit form.** -/
theorem R_le_iff_exit {K : ℝ} (hK : 1 ≤ K) {T X : ℕ} (hne : (survSet K T).Nonempty) :
    R K T ≤ X ↔ ∃ x, 0 < x ∧ x ≤ X ∧ firstExitGT K x T := by
  rw [R_le_iff hne]
  exact ⟨fun ⟨x, a, b, c⟩ => ⟨x, a, b, (firstExitGT_iff hK x T).mpr c⟩,
         fun ⟨x, a, b, c⟩ => ⟨x, a, b, (firstExitGT_iff hK x T).mp c⟩⟩

/-- `R` is nondecreasing in the depth. -/
theorem R_mono_depth {K : ℝ} {T : ℕ} (hne : (survSet K (T + 1)).Nonempty) :
    R K T ≤ R K (T + 1) :=
  Nat.sInf_le (survSet_antitone_depth (R_mem hne))

/-- `R` is nonincreasing in the width. -/
theorem R_antitone_width {K K' : ℝ} (h : K ≤ K') {T : ℕ} (hne : (survSet K T).Nonempty) :
    R K' T ≤ R K T :=
  Nat.sInf_le (survSet_mono_width h (R_mem hne))

/-- **Corollary 7, the plateau-end rule.** The minimum is unchanged at the next depth exactly
when the current minimiser survives one step longer. -/
theorem R_succ_eq_iff {K : ℝ} {T : ℕ} (hne : (survSet K T).Nonempty)
    (hne' : (survSet K (T + 1)).Nonempty) :
    R K (T + 1) = R K T ↔ SurvivesR K (T + 1) (R K T) := by
  constructor
  · intro h
    have := R_survives hne'
    rwa [h] at this
  · intro h
    refine le_antisymm (Nat.sInf_le ⟨R_pos hne, h⟩) (R_mono_depth hne')

/-- **Corollary 8(a).** An exponential floor on `R` bounds the latest first exit. Stated as the
contrapositive transfer, with the strict inequality in the right place. -/
theorem exit_le_of_floor {K : ℝ} {c lam : ℝ} {T X : ℕ}
    (hfloor : c * lam ^ T ≤ (R K T : ℝ)) (hne : (survSet K T).Nonempty)
    (hwit : ∃ x, 0 < x ∧ x ≤ X ∧ SurvivesR K T x) : c * lam ^ T ≤ (X : ℝ) := by
  have : R K T ≤ X := (R_le_iff hne).mpr hwit
  exact hfloor.trans (by exact_mod_cast this)

/-- **Corollary 8(b).** A bound on the latest first exit forces a floor on `R`: if no positive
seed `≤ X` survives through `T`, then `X < R K T`. -/
theorem lt_R_of_no_witness {K : ℝ} {T X : ℕ} (hne : (survSet K T).Nonempty)
    (h : ¬ ∃ x, 0 < x ∧ x ≤ X ∧ SurvivesR K T x) : X < R K T := by
  by_contra hc
  exact h ((R_le_iff hne).mp (not_lt.mp hc))

end Corridor
