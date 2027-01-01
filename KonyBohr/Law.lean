/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Entropy and convolution of laws on a finite group -/

public section

noncomputable section

open Finset Real

namespace KonyBohr

/-- The probability simplex on a finite type. -/
abbrev Law (G : Type*) [Fintype G] := {f : G → ℝ // (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}

namespace Law

variable {G : Type*} [Fintype G] (X Y Z : Law G)

lemma nn (x : G) : 0 ≤ X.val x := X.property.1 x

@[simp] lemma total : ∑ x, X.val x = 1 := X.property.2

/-- Expectation under a finite law. -/
@[expose] def E (f : G → ℝ) := ∑ x, X.val x * f x

@[simp] lemma E_const (c : ℝ) : X.E (fun _ => c) = c := by
  simp [E, ← sum_mul]

lemma E_sub (f g : G → ℝ) :
    X.E (fun x => f x - g x) = X.E f - X.E g := by
  simp [E, mul_sub, sum_sub_distrib]

lemma E_add (f g : G → ℝ) :
    X.E (fun x => f x + g x) = X.E f + X.E g := by
  simp [E, mul_add, sum_add_distrib]

lemma E_mul (c : ℝ) (f : G → ℝ) : X.E (fun x => c * f x) = c * X.E f := by
  simp [E, mul_sum, mul_left_comm]

lemma E_comm (f : G → G → ℝ) :
    X.E (fun x => Y.E (f x)) = Y.E (fun y => X.E fun x => f x y) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma E_mono {f g : G → ℝ} (h : ∀ x, 0 < X.val x → f x ≤ g x) : X.E f ≤ X.E g := by
  refine sum_le_sum fun x _ => ?_
  rcases (X.nn x).eq_or_lt with h0 | hx
  · simp [← h0]
  exact mul_le_mul_of_nonneg_left (h x hx) hx.le

lemma E_congr {f g : G → ℝ} (h : ∀ x, 0 < X.val x → f x = g x) : X.E f = X.E g :=
  le_antisymm (X.E_mono fun x hx => (h x hx).le) (X.E_mono fun x hx => (h x hx).ge)

lemma E_le {f : G → ℝ} {c : ℝ} (h : ∀ x, 0 < X.val x → f x ≤ c) : X.E f ≤ c :=
  (X.E_mono (g := fun _ => c) h).trans_eq (X.E_const c)

lemma le_E {f : G → ℝ} {c : ℝ} (h : ∀ x, 0 < X.val x → c ≤ f x) : c ≤ X.E f :=
  (X.E_const c).symm.trans_le (X.E_mono h)

/-- Information content, used only on the support of the law. -/
@[expose] def info (x : G) := -log (X.val x)

/-- Shannon entropy in nats. -/
@[expose] def H := X.E X.info

lemma continuous_H : Continuous (fun X : Law G => X.H) := by
  have eq : (fun X : Law G => X.H) = fun X => ∑ x, negMulLog (X.val x) := by
    ext X
    simp [H, E, info, negMulLog_def]
  rw [eq]
  exact continuous_finsetSum _ fun x _ =>
    continuous_negMulLog.comp ((continuous_apply x).comp continuous_subtype_val)

/-- Gibbs' inequality with a possibly unnormalised comparison weight. -/
lemma gibbs (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) (hp : ∀ x, 0 < X.val x → 0 < q x) :
    X.H ≤ X.E (fun x => -log (q x)) + (∑ x, q x) - 1 := by
  have aux (x : G) : X.val x * X.info x ≤
      X.val x * -log (q x) + q x - X.val x := by
    rcases (X.nn x).eq_or_lt with h0 | hx
    · simpa [← h0] using hq x
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp x hx) hx)) hx.le
    rw [log_div (hp x hx).ne' hx.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne'] at h
    unfold info
    linarith
  simpa only [H, E, sum_sub_distrib, sum_add_distrib, total] using
    sum_le_sum (s := univ) fun x _ => aux x

lemma cross (h : ∀ x, 0 < X.val x → 0 < Y.val x) : X.H ≤ X.E Y.info := by
  simpa using! X.gibbs Y.val Y.nn h

variable [AddCommGroup G]

/-- Distribution of a sum of independent variables. -/
@[expose] def conv : Law G :=
  ⟨fun z => ∑ x, X.val x * Y.val (z - x), by
    constructor
    · exact fun z => sum_nonneg fun x _ => mul_nonneg (X.nn x) (Y.nn _)
    · simp only [sum_comm (f := fun z x => X.val x * Y.val (z - x)),
        ← mul_sum, show ∀ x, ∑ z, Y.val (z - x) = 1 from
          fun x => ((Equiv.subRight x).sum_comp Y.val).trans Y.total, mul_one, total]⟩

scoped infixl:70 " ⋆ₗ " => KonyBohr.Law.conv

lemma conv_pos {x y : G} (hx : 0 < X.val x) (hy : 0 < Y.val y) :
    0 < (X ⋆ₗ Y).val (x + y) := by
  apply lt_of_lt_of_le _ (single_le_sum
    (f := fun a => X.val a * Y.val (x + y - a))
    (fun a _ => mul_nonneg (X.nn a) (Y.nn _)) (mem_univ x))
  simpa using mul_pos hx hy

lemma E_conv (f : G → ℝ) :
    (X ⋆ₗ Y).E f = X.E fun x => Y.E fun y => f (x + y) := by
  change ∑ z, (∑ x, X.val x * Y.val (z - x)) * f z = _
  simp only [sum_mul, E, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun z => X.val x * Y.val (z - x) * f z)]
  simp [mul_assoc]

omit [AddCommGroup G] in
lemma ext_E (h : ∀ f, X.E f = Y.E f) : X = Y := by
  classical
  apply Subtype.ext
  funext x
  simpa [E] using h (fun y => if y = x then 1 else 0)

lemma conv_comm : X ⋆ₗ Y = Y ⋆ₗ X := by
  apply ext_E
  intro f
  rw [E_conv, E_conv, E_comm]
  simp [add_comm]

lemma conv_assoc : X ⋆ₗ Y ⋆ₗ Z = X ⋆ₗ (Y ⋆ₗ Z) := by
  apply ext_E
  intro f
  simp only [E_conv, add_assoc]

lemma continuous_conv :
    Continuous (fun P : Law G × Law G => P.1 ⋆ₗ P.2) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun z => continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply (z - x)).comp (continuous_subtype_val.comp continuous_snd))

end Law
end KonyBohr
