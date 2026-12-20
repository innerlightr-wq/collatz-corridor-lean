/-
Copyright (c) 2026 Elias De Jesús. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/
import Corridor.Basic

/-!
# The correction functional `D` and the repeat identity

This is the algebraic core of Theorem 15 of the manuscript. With

```
D t = (4 * x t + 1) / C t
```

the increment `D (t+1) - D t = 1 / C t` holds **exactly on both branches** of the shortcut map,
so `D` telescopes. If the orbit repeats, `x (a+p) = x a` with `p > 0`, then writing
`r = C (a+p) / C a` the telescoped sum becomes

```
(1 / r - 1) * D a = ∑ i ∈ Ico a (a+p), 1 / C i
```

and the strict positivity of the right-hand side forces `0 < r < 1`.

Everything here is exact rational arithmetic; no analytic input is used.
-/

namespace Corridor

open Finset

/-- The correction functional `D t = (4 x_t + 1) / C_t`. -/
def Dq (x t : ℕ) : ℚ := (4 * (orb x t : ℚ) + 1) / Cq x t

theorem Dq_pos (x t : ℕ) : 0 < Dq x t := by
  unfold Dq
  have h1 : (0:ℚ) < 4 * (orb x t : ℚ) + 1 := by positivity
  exact div_pos h1 (Cq_pos x t)

@[simp] theorem Dq_zero (x : ℕ) : Dq x 0 = 4 * (x : ℚ) + 1 := by simp [Dq]

theorem Dq_eq (x t : ℕ) : Dq x t = (4 * (orb x t : ℚ) + 1) * 2 ^ t / 3 ^ J x t := by
  unfold Dq Cq
  rw [div_div_eq_mul_div]

/-- The uniform form of the successor: **both** branches give the same expression. -/
theorem Dq_succ (x t : ℕ) :
    Dq x (t + 1) = (2 * (orb x t : ℚ) + 1) * 2 ^ (t + 1) / 3 ^ J x t := by
  rw [Dq_eq, orb_succ, J_succ]
  rcases Nat.even_or_odd (orb x t) with he | ho
  · have h0 : orb x t % 2 = 0 := Nat.even_iff.mp he
    have hU : 2 * Divergence.U (orb x t) = orb x t := Divergence.two_mul_U_of_even h0
    have hUq : 2 * (Divergence.U (orb x t) : ℚ) = (orb x t : ℚ) := by exact_mod_cast hU
    have hite : (if orb x t % 2 = 1 then 1 else 0) = 0 := by simp [h0]
    rw [hite, add_zero]
    have h4 : 4 * (Divergence.U (orb x t) : ℚ) + 1 = 2 * (orb x t : ℚ) + 1 := by linarith
    rw [h4]
  · have h1 : orb x t % 2 = 1 := Nat.odd_iff.mp ho
    have hU : 2 * Divergence.U (orb x t) = 3 * orb x t + 1 := Divergence.two_mul_U_of_odd h1
    have hUq : 2 * (Divergence.U (orb x t) : ℚ) = 3 * (orb x t : ℚ) + 1 := by exact_mod_cast hU
    have hite : (if orb x t % 2 = 1 then 1 else 0) = 1 := by simp [h1]
    rw [hite]
    have h4 : 4 * (Divergence.U (orb x t) : ℚ) + 1 = 3 * (2 * (orb x t : ℚ) + 1) := by linarith
    rw [h4, pow_succ]
    field_simp
    ring

/-- **The exact increment.** `D (t+1) - D t = 1 / C t` on both branches. -/
theorem Dq_succ_sub (x t : ℕ) : Dq x (t + 1) - Dq x t = 1 / Cq x t := by
  rw [Dq_succ, Dq_eq]
  unfold Cq
  rw [one_div_div]
  field_simp
  ring

/-- `D` telescopes: `D n = (4x+1) + ∑_{s<n} 1 / C s`. -/
theorem Dq_telescope (x n : ℕ) :
    Dq x n = (4 * (x : ℚ) + 1) + ∑ s ∈ range n, 1 / Cq x s := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      have := Dq_succ_sub x n
      linarith

/-- The telescoped difference over a window. -/
theorem Dq_sub_Ico (x a n : ℕ) (h : a ≤ n) :
    Dq x n - Dq x a = ∑ i ∈ Ico a n, 1 / Cq x i := by
  rw [Dq_telescope, Dq_telescope, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive (fun i => 1 / Cq x i) (Nat.zero_le a) h]
  ring

/-- **The repeat identity.** If the orbit returns, `x (a+p) = x a`, then with
`r = C (a+p) / C a` the window sum of reciprocals equals `(1/r - 1) * D a`. -/
theorem repeat_identity {x a p : ℕ} (hp : 0 < p) (hrep : orb x (a + p) = orb x a) :
    (1 / (Cq x (a + p) / Cq x a) - 1) * Dq x a = ∑ i ∈ Ico a (a + p), 1 / Cq x i := by
  have hCa := Cq_pos x a
  have hCap := Cq_pos x (a + p)
  have key : Dq x (a + p) = (1 / (Cq x (a + p) / Cq x a)) * Dq x a := by
    unfold Dq
    rw [hrep, one_div_div]
    field_simp
  rw [← Dq_sub_Ico x a (a + p) (Nat.le_add_right _ _), key]
  ring

/-- The window sum of reciprocals is strictly positive. -/
theorem sum_recip_pos {x a p : ℕ} (hp : 0 < p) :
    0 < ∑ i ∈ Ico a (a + p), 1 / Cq x i := by
  apply Finset.sum_pos
  · intro i _; exact one_div_pos.mpr (Cq_pos x i)
  · exact ⟨a, Finset.mem_Ico.mpr ⟨le_refl a, Nat.lt_add_of_pos_right hp⟩⟩

/-- **A repeat forces the lap multiplier below one.** -/
theorem repeat_ratio_lt_one {x a p : ℕ} (hp : 0 < p) (hrep : orb x (a + p) = orb x a) :
    Cq x (a + p) / Cq x a < 1 := by
  set r := Cq x (a + p) / Cq x a with hr
  have hrpos : 0 < r := div_pos (Cq_pos x (a + p)) (Cq_pos x a)
  have hid := repeat_identity hp hrep
  have hsum := sum_recip_pos (x := x) (a := a) (p := p) hp
  have hD := Dq_pos x a
  have h1 : 0 < (1 / r - 1) * Dq x a := by rw [hid]; exact hsum
  have h2 : 0 < 1 / r - 1 := by
    rcases le_or_gt (1 / r - 1) 0 with hc | hc
    · nlinarith [hD]
    · exact hc
  have h3 : r * (1 / r) = 1 := by field_simp
  nlinarith [hrpos, h2, h3]

theorem repeat_ratio_pos {x a p : ℕ} : 0 < Cq x (a + p) / Cq x a :=
  div_pos (Cq_pos x (a + p)) (Cq_pos x a)

end Corridor
