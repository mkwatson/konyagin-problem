/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Growth

/-! # Small entropy increments and approximate periods -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
namespace Law

variable {G : Type*} [Fintype G] (X Y : Law G)

lemma log_perturb {e u : ℝ} (he : |e| ≤ 1 / 2) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    e * u - 2 * e ^ 2 ≤ log (1 + e * u) := by
  have hlo : -(1 / 2) ≤ e * u :=
    (abs_le.mp (show |e * u| ≤ 1 / 2 by
      rw [abs_mul, abs_of_nonneg hu]
      exact (mul_le_of_le_one_right (abs_nonneg e) hu').trans he)).1
  have hp : 0 < 1 + e * u := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have r := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at r
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  apply le_of_mul_le_mul_left _ hp
  linarith only [r, mul_le_mul_of_nonneg_left hu2 (sq_nonneg e),
    mul_le_mul_of_nonneg_left hlo (sq_nonneg e)]

/-- A one-sided variation estimate, by tilting the comparison weights in Gibbs' inequality. -/
lemma tilt (h : ∀ x, 0 < X.val x → 0 < Y.val x) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {e : ℝ} (he : |e| ≤ 1 / 2) :
    e * (X.E f - Y.E f) ≤ X.E Y.info - X.H + 2 * e ^ 2 := by
  have hp (x : G) : 0 < 1 + e * f x := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp he).1 (hf x).1
    linarith [(hf x).2]
  let q := fun x => Y.val x * (1 + e * f x)
  have hq : ∑ x, q x = 1 + e * Y.E f := by
    change Y.E (fun x => 1 + e * f x) = _
    rw [E_add, E_const, E_mul]
  have hg := X.gibbs q (fun x => mul_nonneg (Y.nn _) (hp x).le)
    (fun x hx => mul_pos (h x hx) (hp x))
  rw [hq] at hg
  have hl : X.E (fun x => -log (q x)) ≤
      X.E (fun x => Y.info x - e * f x + 2 * e ^ 2) := by
    refine X.E_mono fun x hx => ?_
    unfold q info
    rw [log_mul (h x hx).ne' (hp x).ne']
    linarith only [log_perturb he (hf x).1 (hf x).2]
  rw [E_add, E_sub, E_mul, E_const] at hl
  linarith only [hg, hl]

lemma close (h : ∀ x, 0 < X.val x → 0 < Y.val x) {b : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1 / 2) (hD : X.E Y.info - X.H ≤ b ^ 2)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |X.E f - Y.E f| ≤ 3 * b := by
  have hp := X.tilt Y h f hf ((abs_of_pos hb).trans_le hb')
  have hn := X.tilt Y h f hf (show |-b| ≤ 1 / 2 by rwa [abs_neg, abs_of_pos hb])
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hb <;> linarith only [hD, hp, hn]

variable [AddCommGroup G]

/-- The translate by a fixed group element. -/
@[expose] def shift (x : G) : Law G :=
  ⟨fun y => X.val (y - x), fun _ => X.nn _, ((Equiv.subRight x).sum_comp X.val).trans X.total⟩

lemma E_shift (x : G) (f : G → ℝ) : (X.shift x).E f = X.E fun y => f (x + y) := by
  unfold E
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => (X.shift x).val z * f z)]
  simp [shift]

lemma H_shift (x : G) : (X.shift x).H = X.H := by
  unfold H
  rw [E_shift]
  simp [info, shift]
  rfl

/-- The divergence of a single translate from the mixture. -/
@[expose] def cost (x : G) := (Y.shift x).E (X ⋆ₗ Y).info - Y.H

lemma E_cost : X.E (X.cost Y) = (X ⋆ₗ Y).H - Y.H := by
  unfold cost
  simp only [E_sub, E_shift, E_const, H, E_conv]

lemma dominated {x : G} (hx : 0 < X.val x) (z : G) (hz : 0 < (Y.shift x).val z) :
    0 < (X ⋆ₗ Y).val z := by
  have h := X.conv_pos Y hx (show 0 < Y.val (z - x) from hz)
  rwa [add_sub_cancel] at h

lemma cost_nonneg {x : G} (hx : 0 < X.val x) : 0 ≤ X.cost Y x := by
  have h := (Y.shift x).cross _ (X.dominated Y hx)
  rw [H_shift] at h
  exact sub_nonneg.mpr h

lemma period {x y : G} (hx : 0 < X.val x) (hy : 0 < X.val y)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hx' : X.cost Y x ≤ b ^ 2) (hy' : X.cost Y y ≤ b ^ 2)
    (f : G → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    |Y.E (fun z => f (x - y + z)) - Y.E f| ≤ 6 * b := by
  let g := fun z => f (z - y)
  have aux (a : G) (ha : 0 < X.val a) (ha' : X.cost Y a ≤ b ^ 2) :
      |Y.E (fun z => f (a - y + z)) - (X ⋆ₗ Y).E g| ≤ 3 * b := by
    have h := (Y.shift a).close _ (X.dominated Y ha) hb hb'
      (by rw [H_shift]; exact ha') g (fun z => hf _)
    rw [E_shift] at h
    simpa only [g, add_sub_right_comm] using h
  have h := aux y hy hy'
  simp only [sub_self, zero_add] at h
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp (aux x hx hx')).1,
    (abs_le.mp (aux x hx hx')).2, (abs_le.mp h).1, (abs_le.mp h).2]

end Law
end KonyBohr
