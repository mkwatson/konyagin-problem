/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Statement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Choice of tuple length at the two scales -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {k : ℕ}

/-- Rounding up the tuple length preserves the moment estimate, while the previous
integer still gives a usable bound for the size of a span. -/
lemma ceil_rank {a z X b : ℝ} (ha : 0 < a) (hz : 2 * a < z) (hb : 0 ≤ b)
    (h : 2 * X * a ≤ z * (z + b)) :
    ∃ k : ℕ, 3 ≤ k ∧ ((k - 1 : ℕ) : ℝ) * a ≤ z ∧ 2 * X ≤ k * (z + b) := by
  let k := ⌈z / a⌉₊
  have hlow : z ≤ k * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hk : 3 ≤ k := by
    have ht : (2 : ℝ) < k := lt_of_mul_lt_mul_right (hz.trans_le hlow) ha.le
    exact_mod_cast ht
  refine ⟨k, hk, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    apply (le_div_iff₀ ha).mp
    have hz' : 0 < z := by linarith
    have hlt : (k : ℝ) < z / a + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  · apply le_of_mul_le_mul_right _ ha
    exact h.trans ((mul_le_mul_of_nonneg_right hlow (by linarith : 0 ≤ z + b)).trans_eq
      (by ring))

/-- A third moment or higher absorbs the factor four in the exceptional set estimate. -/
lemma scale_constant (hk : 3 ≤ k) : 4 * (5 : ℝ) ^ k ≤ 8 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add, ← mul_assoc]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
    (by positivity) (by positivity)

/-- Convert the logarithmic condition on the tuple length to the moment inequality. -/
lemma scale_bound {H n w q z E : ℝ} (hn : 0 < n) (hH : 0 < H)
    (hq : 0 < q) (hw : 0 ≤ w) (hwH : 2 * w * H ≤ 5 * q)
    (hk : 3 ≤ k) (hE : 8 * exp z ≤ exp E)
    (hr : 2 * log q ≤ k * (z + log (H / n))) :
    4 * q ^ 2 * (2 * n * w) ^ k ≤ (exp E * q) ^ k := by
  have hqk : q ^ 2 ≤ exp (z + log (H / n)) ^ k := by
    have h := exp_le_exp.mpr hr
    rw [two_mul, exp_add, exp_log hq, exp_nat_mul] at h
    simpa [sq] using h
  have hbase : exp (z + log (H / n)) * (2 * n * w) ≤ 5 * (exp z * q) := by
    rw [exp_add, exp_log (by positivity)]
    calc
      _ = exp z * (2 * w * H) := by field_simp
      _ ≤ exp z * (5 * q) := mul_le_mul_of_nonneg_left hwH (exp_pos _).le
      _ = _ := by ring
  calc
    _ ≤ 4 * exp (z + log (H / n)) ^ k * (2 * n * w) ^ k := by gcongr
    _ = 4 * (exp (z + log (H / n)) * (2 * n * w)) ^ k := by ring
    _ ≤ 4 * (5 * (exp z * q)) ^ k := by gcongr
    _ = 4 * 5 ^ k * (exp z * q) ^ k := by ring
    _ ≤ 8 ^ k * (exp z * q) ^ k := by gcongr; exact scale_constant hk
    _ = (8 * exp z * q) ^ k := by ring
    _ ≤ _ := by gcongr

/-- Take `z = 3 √(a X) / 2` at the first scale and `z = 2 a X / b` at the second.
In each case the exponent has room for the factor eight in the load estimate. -/
lemma scale_parameters {a X b : ℝ} (ha : 0 < a) (hX : 4 * a ≤ X)
    (hb : 0 < b) (hbX : 4 * b ≤ X) :
    (∃ z, 2 * a < z ∧ z + 3 * a ≤ 3 * √a * √X ∧ 2 * X * a ≤ z * (z + 0)) ∧
    (∃ z, 2 * a < z ∧ z + 3 * a ≤ 3 * a * X / b ∧ 2 * X * a ≤ z * (z + b)) := by
  have hq : 0 < X := by linarith
  constructor
  · let t := √a * √X
    have ht : t ^ 2 = a * X := by unfold t; rw [mul_pow, sq_sqrt ha.le, sq_sqrt hq.le]
    have ht' : 0 ≤ t := by unfold t; positivity
    have hl : 2 * a ≤ t := by nlinarith [mul_le_mul_of_nonneg_left hX ha.le]
    refine ⟨3 / 2 * t, by linarith, ?_, ?_⟩
    · rw [mul_assoc]
      change _ ≤ 3 * t
      linarith
    · nlinarith [sq_nonneg t]
  · let z := 2 * a * X / b
    have hzb : z * b = 2 * a * X := div_mul_cancel₀ _ hb.ne'
    have hl : 8 * a ≤ z := by
      apply le_of_mul_le_mul_right _ hb
      nlinarith [mul_le_mul_of_nonneg_left hbX ha.le]
    refine ⟨z, by linarith, ?_, ?_⟩
    · apply (le_div_iff₀ hb).mpr
      nlinarith [mul_le_mul_of_nonneg_left hbX ha.le]
    · nlinarith [sq_nonneg z]

end KonyObs
