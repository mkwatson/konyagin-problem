/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Periods

/-! # Explicit scales for entropy growth and simultaneous approximation -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
open scoped Pointwise

variable {L : ℝ}

lemma log_large (hL : 1024 ≤ L) : 1 ≤ log L := by
  rw [le_log_iff_exp_le (by linarith)]
  linarith [exp_one_lt_d9]

lemma exponent_bounds (hL : 1024 ≤ L) :
    0 ≤ L / (1024 * log L) ∧ L / (1024 * log L) ≤ L / 4 := by
  have hl := log_large hL
  have hp : 0 < L := by linarith
  have hp' : 0 < log L := by linarith
  exact ⟨by positivity, div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)⟩

lemma scale_lower (hL : 1024 ≤ L) : L ^ 6 ≤ (2 : ℝ) ^ ⌈9 * log L⌉₊ := by
  have hp : 0 < L := by linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow]
  push_cast
  have h : 2 / 3 ≤ log 2 := by linarith [log_two_gt_d9]
  linarith only [mul_le_mul (Nat.le_ceil (9 * log L)) h (by norm_num)
    (by positivity : (0 : ℝ) ≤ ⌈9 * log L⌉₊)]

lemma step_budget (hL : 1024 ≤ L) :
    L / 4 < ((2 : ℝ) ^ ⌈9 * log L⌉₊ - 1) * ((1 / (640 * L)) ^ 2 / 2) := by
  have hp : 0 < L := by linarith
  have h := pow_le_pow_left₀ (by norm_num) hL 3
  have h' : 204800 * L ^ 3 + 1 < (2 : ℝ) ^ ⌈9 * log L⌉₊ := by
    have ht : 204801 ≤ L ^ 3 := by linarith
    linarith only [scale_lower hL, mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ L ^ 3), ht]
  field_simp
  linarith only [h']

/-- The differences of a large subset nearly preserve a function whose value at zero
is large compared to its total mass. -/
theorem periods_of_small_doubling {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (hn : (A.card : ℝ) = exp L) (hL : 1024 ≤ L)
    (hdbl : ((A + A).card : ℝ) ≤ exp (L / (1024 * log L)) * A.card) :
    ∃ S ⊆ A, exp (L / 2) ≤ (S.card : ℝ) ∧
      ∃ W : G → ℝ, (∀ z, 0 ≤ W z) ∧ 2 / 9 ≤ W 0 ∧ (∑ z, W z) ≤ exp (3 * L / 2) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ z, W z - 6 * (1 / (640 * L)) ≤ W (z + (x - y)) := by
  have hl := log_large hL
  have hp : 0 < L := by linarith
  have hp' : 0 < log L := by linarith
  refine Law.many_periods hL hA hn (a := 1 / (40 * log L)) (exponent_bounds hL).1
    (by positivity) ?_ ?_ (by positivity) ?_ (step_budget hL) hdbl
  · have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 9 * log L)
    field_simp
    rw [mul_comm 9] at h
    linarith
  · field_simp
    norm_num
  · field_simp
    linarith

lemma depth_upper (hL : 1024 ≤ L) : (⌈4 * L⌉₊ : ℝ) ≤ 5 * L := by
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * L)]

lemma mass_bound (hL : 1024 ≤ L) :
    exp (3 * L / 2) < (2 : ℝ) ^ ⌈4 * L⌉₊ *
      (2 / 9 - ⌈4 * L⌉₊ * (6 * (1 / (640 * L)))) := by
  have hp : 0 < L := by linarith
  have hpow : exp (2 * L) ≤ (2 : ℝ) ^ ⌈4 * L⌉₊ := by
    rw [← le_log_iff_exp_le (by positivity), log_pow]
    have ht := Nat.le_ceil (4 * L)
    linarith only [mul_le_mul ht (by linarith [log_two_gt_d9] : 1 / 2 ≤ log 2)
      (by norm_num) (by positivity : (0 : ℝ) ≤ ⌈4 * L⌉₊)]
  have hr : 1 / 8 ≤ 2 / 9 - ⌈4 * L⌉₊ * (6 * (1 / (640 * L))) := by
    field_simp
    linarith [depth_upper hL]
  apply lt_of_lt_of_le _ (mul_le_mul hpow hr (by norm_num) (by positivity))
  rw [show 2 * L = 3 * L / 2 + L / 2 by ring, exp_add, mul_assoc]
  exact lt_mul_of_one_lt_right (exp_pos _) (by linarith [add_one_le_exp (L / 2)])

lemma depth_lt {n : ℕ} (hn : (n : ℝ) = exp L) (hL : 1024 ≤ L) :
    2 * ⌈4 * L⌉₊ < n := by
  have h : 2 * (⌈4 * L⌉₊ : ℝ) < n := by
    rw [hn]
    nlinarith [depth_upper hL, quadratic_le_exp_of_nonneg (by linarith : 0 ≤ L)]
  exact_mod_cast h

lemma cubes_lt {p n : ℕ} (hp : 0 < p) (hn : (n : ℝ) = exp L) (hL : 1024 ≤ L)
    (hu : L ≤ √(log p) / 4) : (n ^ 3) ^ ⌈4 * L⌉₊ < p := by
  have h : 0 < (p : ℝ) := by exact_mod_cast hp
  have hs : 16 * L ^ 2 ≤ log p := by
    have hl := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp)
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 4 * L)
      (by linarith : 4 * L ≤ √(log p)) 2
    rw [sq_sqrt hl] at hsq
    linarith
  suffices ((n : ℝ) ^ 3) ^ ⌈4 * L⌉₊ < p by exact_mod_cast this
  rw [hn, ← exp_nat_mul, ← exp_nat_mul, ← lt_log_iff_exp_lt h]
  push_cast
  have hp' : 0 < L := by linarith
  linarith only [hs, mul_le_mul_of_nonneg_right (depth_upper hL) hp'.le, sq_pos_of_pos hp']

end KonyBohr
