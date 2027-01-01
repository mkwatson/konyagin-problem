/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Variation

/-! # Many approximate periods of a function with small total mass -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
namespace Law

variable {G : Type*} [Fintype G] {L b : ℝ} (μ : Law G)

lemma info_nonneg (x : G) : 0 ≤ μ.info x := by
  have h : μ.val x ≤ 1 :=
    (single_le_sum (f := μ.val) (fun z _ => μ.nn z) (mem_univ x)).trans_eq μ.total
  exact neg_nonneg.mpr (log_nonpos (μ.nn _) h)

/-- Truncate a multiple of the density at one. Its mean under the law is large,
and its sum under counting measure is small. -/
lemma heavy_test (hL : 0 < L) (hμ : μ.H ≤ 7 * L / 6) :
    ∃ f : G → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      2 / 9 ≤ μ.E f ∧ ∑ z, f z ≤ exp (3 * L / 2) := by
  let f := fun z => min 1 (exp (3 * L / 2) * μ.val z)
  have hf (z : G) : 0 ≤ f z ∧ f z ≤ 1 :=
    ⟨le_min zero_le_one (mul_nonneg (exp_pos _).le (μ.nn _)), min_le_left _ _⟩
  refine ⟨f, hf, ?_, ?_⟩
  · have h : 3 * L / 2 ≤ μ.E (fun z => 3 * L / 2 * f z + μ.info z) := by
      refine μ.le_E fun z hz => ?_
      unfold f
      rcases le_total 1 (exp (3 * L / 2) * μ.val z) with h | h
      · rw [min_eq_left h, mul_one]
        exact le_add_of_nonneg_right (μ.info_nonneg z)
      rw [min_eq_right h]
      have hl := log_le_log (mul_pos (exp_pos _) hz) h
      rw [log_mul (exp_pos _).ne' hz.ne', log_exp, log_one] at hl
      unfold info
      exact (show 3 * L / 2 ≤ -log (μ.val z) by linarith).trans
        (le_add_of_nonneg_left (by positivity))
    rw [E_add, E_mul] at h
    apply le_of_mul_le_mul_left _ hL
    unfold H at hμ
    linarith only [h, hμ]
  · calc
      _ ≤ ∑ z, exp (3 * L / 2) * μ.val z := sum_le_sum fun z _ => min_le_right _ _
      _ = _ := by rw [← mul_sum, total, mul_one]

variable [AddCommGroup G]

lemma sum_shift_E (f : G → ℝ) :
    ∑ z, μ.E (fun u => f (z + u)) = ∑ z, f z := by
  unfold E
  rw [sum_comm]
  simp only [← mul_sum, show ∀ u, (∑ z, f (z + u)) = ∑ z, f z from
    fun u => Equiv.sum_comp (Equiv.addRight u) f, ← sum_mul, total, one_mul]

variable [DecidableEq G] {A : Finset G} (X : Law G)

omit [DecidableEq G] in
/-- A small set of good translates would let us encode the input too cheaply.
Give every element of `A` weight `exp (-L)` and each good element an extra `exp (-L/2)`. -/
lemma many_good (hL : 1024 ≤ L) (hn : (A.card : ℝ) = exp L)
    (hX : X ∈ onSet A) (hx : L - L / 24 ≤ X.H)
    (hb : 0 < b) (hd : (X ⋆ₗ μ).H - μ.H ≤ b ^ 2 / 2) :
    ∃ S ⊆ A, exp (L / 2) ≤ (S.card : ℝ) ∧
      ∀ x ∈ S, 0 < X.val x ∧ X.cost μ x ≤ b ^ 2 := by
  classical
  let S := {x ∈ A | 0 < X.val x ∧ X.cost μ x ≤ b ^ 2}
  refine ⟨S, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
  by_contra! hs
  let q := fun x => (if x ∈ A then exp (-L) else 0) +
    (if x ∈ S then exp (-(L / 2)) else 0)
  have hq (x : G) (h : 0 < X.val x) : exp (-L) ≤ q x := by
    simp only [q, ite_eq_left (hX x h), le_add_iff_nonneg_right]
    split <;> positivity
  have hg := X.gibbs q (by intro x; unfold q; split_ifs <;> positivity)
    fun x h => (exp_pos _).trans_le (hq x h)
  have sumq : ∑ x, q x ≤ 2 := by
    suffices 1 + S.card * (exp (L / 2))⁻¹ ≤ (2 : ℝ) by
      simpa [q, sum_add_distrib, hn, exp_neg, (exp_pos L).ne'] using this
    have h : S.card * (exp (L / 2))⁻¹ < (1 : ℝ) := by
      rw [← div_eq_mul_inv, div_lt_one (exp_pos _)]
      exact hs
    linarith
  let c := L / 2 / b ^ 2
  have hp : 0 < L := by linarith
  have hc : 0 < c := by unfold c; positivity
  have bound : X.E (fun x => -log (q x)) ≤
      X.E (fun x => L / 2 + c * X.cost μ x) := by
    refine X.E_mono fun x h => ?_
    by_cases hcost : X.cost μ x ≤ b ^ 2
    · have hxS : x ∈ S := mem_filter.mpr ⟨hX x h, h, hcost⟩
      have hq' : exp (-(L / 2)) ≤ q x := by
        simp [q, hxS, hX x h, (exp_pos _).le]
      have hl := log_le_log (exp_pos _) hq'
      rw [log_exp] at hl
      linarith only [hl, mul_nonneg hc.le (X.cost_nonneg μ h)]
    have hl := log_le_log (exp_pos _) (hq x h)
    rw [log_exp] at hl
    have hu := mul_le_mul_of_nonneg_left (le_of_not_ge hcost) hc.le
    have he : c * b ^ 2 = L / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hu, he, hl]
  rw [E_add, E_const, E_mul, E_cost] at bound
  have hu := mul_le_mul_of_nonneg_left hd hc.le
  have he : c * (b ^ 2 / 2) = L / 4 := by unfold c; field_simp; ring
  linarith only [hg, hx, sumq, bound, hu, he, hL]

open scoped Pointwise

lemma many_periods (hL : 1024 ≤ L) (hA : A.Nonempty) (hn : (A.card : ℝ) = exp L)
    {k a : ℝ} {J : ℕ} (hk : 0 ≤ k) (ha : 0 < a) (hJ : 4 * a * J ≤ 1)
    (hloss : 24 * k ≤ a * L) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hd : L / 4 < ((2 : ℝ) ^ J - 1) * (b ^ 2 / 2))
    (hdbl : ((A + A).card : ℝ) ≤ exp k * A.card) :
    ∃ S ⊆ A, exp (L / 2) ≤ (S.card : ℝ) ∧
      ∃ W : G → ℝ, (∀ z, 0 ≤ W z) ∧ 2 / 9 ≤ W 0 ∧ (∑ z, W z) ≤ exp (3 * L / 2) ∧
        ∀ x ∈ S, ∀ y ∈ S, ∀ z, W z - 6 * b ≤ W (z + (x - y)) := by
  obtain ⟨X, hX, μ, hx, hμ, hδ⟩ := slow_growth hA (by rw [hn, log_exp])
    hk ha hJ hloss hd hdbl
  obtain ⟨S, hS, hcard, hgood⟩ := μ.many_good X hL hn hX hx hb hδ
  obtain ⟨f, hf, hf0, hsum⟩ := μ.heavy_test (by linarith : 0 < L) hμ
  refine ⟨S, hS, hcard, fun z => μ.E fun u => f (z + u),
    fun z => μ.le_E fun u _ => (hf _).1, by simpa using hf0,
    (μ.sum_shift_E f).trans_le hsum, ?_⟩
  intro x hxS y hyS z
  obtain ⟨hx', hx''⟩ := hgood x hxS
  obtain ⟨hy', hy''⟩ := hgood y hyS
  have h := X.period μ hx' hy' hb hb' hx'' hy'' (fun u => f (z + u)) fun u => hf _
  simp only [← add_assoc] at h
  linarith only [(abs_le.mp h).1]

end Law
end KonyBohr
