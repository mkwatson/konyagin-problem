/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Minimum
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Dyadic growth of a minimizing pair -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
namespace Law

variable {G : Type*} [Fintype G] [AddCommGroup G] (X Y : Law G)

/-- Law of a sum of independent copies, indexed by the positive integers.
The unused zeroth value agrees with the first. -/
@[expose] def copies : ℕ → Law G
  | 0 => X
  | 1 => X
  | j + 2 => X ⋆ₗ copies (j + 1)

lemma copies_succ {j : ℕ} (hj : 1 ≤ j) : X.copies (j + 1) = X ⋆ₗ X.copies j := by
  cases j with
  | zero => omega
  | succ => rw [copies]

lemma copies_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    X.copies (m + n) = X.copies m ⋆ₗ X.copies n := by
  induction m, hm using Nat.le_induction with
  | base => rw [Nat.add_comm, copies_succ _ hn, copies]
  | succ m hm ih =>
    rw [Nat.succ_add, copies_succ _ (by omega : 1 ≤ m + n),
      copies_succ _ hm, ih, conv_assoc]

lemma copies_mono : Monotone (fun j => (X.copies j).H) := by
  refine monotone_nat_of_le_succ fun j => ?_
  by_cases hj : 1 ≤ j
  · rw [copies_succ _ hj, conv_comm]
    exact H_le_conv _ _
  · have hj' : j = 0 := by omega
    simp [hj', copies]

lemma copies_F {a : ℝ} (hs : ∀ U V, F a (X ⋆ₗ U) (Y ⋆ₗ V) ≤ F a U V)
    (j : ℕ) : F a (X.copies j) (Y.copies j) ≤ F a X Y := by
  induction j with
  | zero => simp [copies]
  | succ j ih =>
    by_cases hj : 1 ≤ j
    · rw [copies_succ _ hj, copies_succ _ hj]
      exact (hs _ _).trans ih
    · have hj' : j = 0 := by omega
      simp [hj', copies]

lemma mean_le : (X.H + Y.H) / 2 ≤ (X ⋆ₗ Y).H := by
  linarith [X.H_le_conv Y, show Y.H ≤ (X ⋆ₗ Y).H by rw [conv_comm]; exact Y.H_le_conv X]

/-- Each doubling multiplies the bound on the entropic sum distance by at most
`1 + 4 * a`. The exponential majorant avoids a separate estimate for powers. -/
lemma dyadic_bound {a k L : ℝ} (ha : 0 ≤ a)
    (hs : ∀ U V, F a (X ⋆ₗ U) (Y ⋆ₗ V) ≤ F a U V)
    (hF : F a X Y ≤ k - 2 * a * L) (hX : X.H ≤ L) (hY : Y.H ≤ L) (i : ℕ) :
    k + a * ((X.copies (2 ^ i)).H + (Y.copies (2 ^ i)).H - 2 * L) ≤
      exp (4 * a * i) * k := by
  induction i with
  | zero =>
    simp only [pow_zero, copies, Nat.cast_zero, mul_zero, exp_zero, one_mul]
    linarith [mul_le_mul_of_nonneg_left (add_le_add hX hY) ha]
  | succ i ih =>
    let P := X.copies (2 ^ i)
    let Q := Y.copies (2 ^ i)
    have hm : 1 ≤ (2 : ℕ) ^ i := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ, Nat.mul_two, copies_add _ hm hm, copies_add _ hm hm]
    have cost : F a P Q ≤ k - 2 * a * L := (X.copies_F Y hs _).trans hF
    have growth : P.H + Q.H + 4 * (k + a * (P.H + Q.H - 2 * L)) ≥
        (P ⋆ₗ P).H + (Q ⋆ₗ Q).H := by
      unfold F at cost
      have h := Q.double_le P
      rw [Q.conv_comm P] at h
      linarith only [cost, P.double_le Q, h]
    have step : (1 + 4 * a) * (k + a * (P.H + Q.H - 2 * L)) ≤
        exp (4 * a) * (exp (4 * a * i) * k) := by
      have hn : 0 ≤ k + a * (P.H + Q.H - 2 * L) := by
        unfold F at cost
        linarith only [cost, P.mean_le Q]
      exact mul_le_mul (by linarith [add_one_le_exp (4 * a)]) ih hn (exp_pos _).le
    rw [Nat.cast_succ, mul_add, mul_one, exp_add, mul_comm (exp (4 * a * i)), mul_assoc]
    change k + a * ((P ⋆ₗ P).H + (Q ⋆ₗ Q).H - 2 * L) ≤ _
    linarith only [step, mul_le_mul_of_nonneg_left growth ha]

lemma exists_step {M : ℕ} {d : ℝ} (hM : 1 ≤ M)
    (h : (X.copies M).H - X.H < (M - 1 : ℝ) * d) :
    ∃ j, 1 ≤ j ∧ j < M ∧ (X ⋆ₗ X.copies j).H - (X.copies j).H ≤ d := by
  by_contra! hf
  have lower (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M) :
      (m - 1 : ℝ) * d ≤ (X.copies m).H - X.H := by
    induction m, hm using Nat.le_induction with
    | base => simp [copies]
    | succ m hm ih =>
      rw [copies_succ _ hm, Nat.cast_succ]
      linarith only [hf m hm hm', ih (by omega)]
  exact h.not_ge (lower M hM le_rfl)

variable [DecidableEq G]

open scoped Pointwise

/-- Find an input of high entropy and a convolution power whose next entropy
increment is small, while its total entropy is still controlled. -/
lemma slow_growth {A : Finset G} (hA : A.Nonempty) {L k a d : ℝ} {J : ℕ}
    (hL : log A.card = L) (hk : 0 ≤ k) (ha : 0 < a) (hJ : 4 * a * J ≤ 1)
    (hloss : 24 * k ≤ a * L) (hd : L / 4 < ((2 : ℝ) ^ J - 1) * d)
    (hdbl : ((A + A).card : ℝ) ≤ exp k * A.card) :
    ∃ X ∈ onSet A, ∃ μ : Law G, L - L / 24 ≤ X.H ∧ μ.H ≤ 7 * L / 6 ∧
      (X ⋆ₗ μ).H - μ.H ≤ d := by
  obtain ⟨X, hX, Y, hY, hcost, hs⟩ := exists_minimum hA a
  have hn : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hD : 0 < ((A + A).card : ℝ) := by exact_mod_cast (hA.add hA).card_pos
  have hF : F a X Y ≤ k - 2 * a * L := by
    have hl := log_le_log hD hdbl
    rw [log_mul (exp_pos _).ne' hn.ne', log_exp, hL] at hl
    rw [hL] at hcost
    linarith only [hcost, hl]
  have hx := (X.H_le_log hX hA).trans_eq hL
  have hy := (Y.H_le_log hY hA).trans_eq hL
  have deficit : 2 * L - (X.H + Y.H) ≤ L / 24 := by
    apply le_of_mul_le_mul_left _ ha
    unfold F at hF
    linarith only [hF, X.mean_le Y, hloss]
  have hm : 1 ≤ (2 : ℕ) ^ J := Nat.one_le_pow _ _ (by decide)
  have bound : (X.copies (2 ^ J)).H ≤ 7 * L / 6 := by
    have hu := (X.dyadic_bound Y ha.le hs hF hx hy J).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hJ) hk)
    have h3 : exp 1 * k ≤ 3 * k :=
      mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) hk
    have hy' : Y.H ≤ (Y.copies (2 ^ J)).H := by
      simpa only [copies] using Y.copies_mono hm
    have hl : L - L / 24 ≤ (Y.copies (2 ^ J)).H := by linarith only [deficit, hx, hy']
    apply le_of_mul_le_mul_left _ ha
    linarith only [hu, h3, hloss, hk, mul_le_mul_of_nonneg_left hl ha.le]
  have lower : L - L / 24 ≤ X.H := by linarith only [hy, deficit]
  have hstep : (X.copies (2 ^ J)).H - X.H < (((2 : ℕ) ^ J : ℕ) - 1 : ℝ) * d := by
    push_cast
    linarith only [bound, lower, hd, show 0 ≤ L by linarith [hx, lower]]
  obtain ⟨j, _, hj, h⟩ := X.exists_step hm hstep
  exact ⟨X, hX, X.copies j, lower, (X.copies_mono hj.le).trans bound, h⟩

end Law
end KonyBohr
