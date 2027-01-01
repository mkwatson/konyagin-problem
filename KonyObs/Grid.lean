/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Statement
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-! # A common dilation from a grid of half-open cells -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {p m d k : ℕ} [Fact p.Prime]

variable {r Q n : ℕ}

omit [Fact p.Prime] in
/-- Two entries with the same grid index differ by strictly less than one cell width. -/
lemma same_cell {x y : ℕ} (hp : 0 < p) (h : x * Q / p = y * Q / p) :
    ((x : ℤ) - y).natAbs * Q < p := by
  have hx := Nat.lt_mul_div_succ (x * Q) hp
  have hy := Nat.lt_mul_div_succ (y * Q) hp
  have hxl := Nat.div_mul_le_self (x * Q) p
  have hyl := Nat.div_mul_le_self (y * Q) p
  rw [h, mul_add, mul_one, mul_comm p] at hx
  rw [mul_add, mul_one, mul_comm p] at hy
  rw [h] at hxl
  have he : ((x : ℤ) - y).natAbs * Q = (((x * Q : ℕ) : ℤ) - (y * Q : ℕ)).natAbs := by
    rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [he]
  omega

/-- Two distinct scalars in the same grid cell give one common dilation. -/
lemma grid_short (g : Fin r → ZMod p) (hq : 0 < Q) (hQ : Q ^ r < p) :
    ∃ ρ : ZMod p, ρ ≠ 0 ∧ ∃ c : Fin r → ℤ,
      ∀ i, (c i : ZMod p) = ρ * g i ∧ (c i).natAbs * Q < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let cell (x : ZMod p) : Fin Q := ⟨x.val * Q / p, by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm Q]
    exact Nat.mul_lt_mul_of_pos_right x.val_lt hq⟩
  let f (s : ZMod p) (i : Fin r) := cell (s * g i)
  obtain ⟨s, t, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa [Fintype.card_fun, ZMod.card] using hQ)
  refine ⟨s - t, sub_ne_zero.mpr hne, fun i => ((s * g i).val : ℤ) - (t * g i).val,
    fun i => ⟨?_, ?_⟩⟩
  · simp [sub_mul]
  · exact same_cell hp (congrArg Fin.val (congrFun he i))

/-- The linear term in the binomial expansion bounds the total digit variation. -/
lemma digit_bound (hm : 2 ≤ m) (hrd : r ≤ d) : r * (m - 1) < m ^ d := by
  have h := one_add_mul_le_pow (show (-2 : ℤ) ≤ ↑(m - 1 : ℕ) by omega) d
  rw [show 1 + ((m - 1 : ℕ) : ℤ) = m by omega] at h
  have h' : 1 + d * (m - 1) ≤ m ^ d := by exact_mod_cast h
  have := Nat.mul_le_mul_right (m - 1) hrd
  omega

/-- Sum the integer representatives with the signed digit differences as coefficients. -/
lemma short_differences (hn : r * (m - 1) < n) (c : Fin r → ℤ)
    (hc : ∀ i, (c i).natAbs * n ^ 3 < p) (x y : Fin r → Fin m) :
    (∑ i, c i * (((x i).val : ℤ) - (y i).val)).natAbs * n ^ 2 < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let f (i : Fin r) := c i * (((x i).val : ℤ) - (y i).val)
  have hi (i : Fin r) : (f i).natAbs * n ^ 3 ≤ (m - 1) * p := by
    unfold f
    rw [Int.natAbs_mul, mul_comm (c i).natAbs, mul_assoc]
    exact Nat.mul_le_mul (by omega) (hc i).le
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  calc
    _ = (∑ i, f i).natAbs * n ^ 3 := by unfold f; ring
    _ ≤ (∑ i, (f i).natAbs) * n ^ 3 :=
      Nat.mul_le_mul_right _ (Int.natAbs_sum_le _ f)
    _ ≤ ∑ _i : Fin r, (m - 1) * p := by rw [sum_mul]; exact sum_le_sum fun i _ => hi i
    _ = r * (m - 1) * p := by simp [mul_assoc]
    _ < n * p := Nat.mul_lt_mul_of_pos_right hn hp
    _ = p * n := mul_comm _ _

/-- A common tail of digits cancels in the difference. -/
lemma box_append {j : ℕ} (g : Fin (r + j) → ZMod p) (z : Fin j → Fin m)
    (x y : Fin r → Fin m) :
    boxMap m g (Fin.append x z) - boxMap m g (Fin.append y z) =
      ∑ i, g (Fin.castAdd j i) * (((x i).val : ZMod p) - (y i).val) := by
  simp only [boxMap, dotProduct, digitVector, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, add_sub_add_right_eq_sub, ← sum_sub_distrib, mul_sub]

end KonyObs
