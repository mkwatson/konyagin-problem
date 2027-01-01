/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Law
public import Mathlib.Algebra.BigOperators.Field

/-! # Conditional laws given a sum of independent variables -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
namespace Law

variable {G : Type*} [Fintype G] [AddCommGroup G] (X Y U V : Law G)

/-- The conditional law of the first summand. At null observations we keep the prior. -/
@[expose] def post (p : G) : Law G :=
  if h : 0 < (X ⋆ₗ U).val p then
    ⟨fun x => X.val x * U.val (p - x) / (X ⋆ₗ U).val p,
      fun x => div_nonneg (mul_nonneg (X.nn x) (U.nn _)) h.le, by
        rw [← sum_div]
        exact div_self h.ne'⟩
  else X

lemma post_pos {x u : G} (hx : 0 < X.val x) (hu : 0 < U.val u) :
    0 < (X.post U (x + u)).val x := by
  have h := X.conv_pos U hx hu
  simp only [post, dite_eq_left h, add_sub_cancel_left]
  exact div_pos (mul_pos hx hu) h

lemma post_info {x u : G} (hx : 0 < X.val x) (hu : 0 < U.val u) :
    (X.post U (x + u)).info x = X.info x + U.info u - (X ⋆ₗ U).info (x + u) := by
  have h := X.conv_pos U hx hu
  simp only [info, post, dite_eq_left h, add_sub_cancel_left, log_div (mul_pos hx hu).ne' h.ne',
    log_mul hx.ne' hu.ne']
  ring

lemma post_weight (p x : G) :
    (X ⋆ₗ U).val p * (X.post U p).val x = X.val x * U.val (p - x) := by
  rcases ((X ⋆ₗ U).nn p).eq_or_lt with h | h
  · have hle : X.val x * U.val (p - x) ≤ (X ⋆ₗ U).val p :=
      single_le_sum (f := fun z => X.val z * U.val (p - z))
        (fun z _ => mul_nonneg (X.nn z) (U.nn _)) (mem_univ x)
    rw [← h, zero_mul]
    exact le_antisymm (mul_nonneg (X.nn _) (U.nn _)) (hle.trans_eq h.symm)
  simp only [post, dite_eq_left h, mul_div_cancel₀ _ h.ne']

lemma E_post (f : G → G → ℝ) :
    (X ⋆ₗ U).E (fun p => (X.post U p).E (f p)) =
      X.E (fun x => U.E fun u => f (x + u) x) := by
  simp only [E, mul_sum, ← mul_assoc, post_weight]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft x) (fun p => X.val x * U.val (p - x) * f p x)]
  simp

/-- The chain rule for the pair consisting of the first summand and the sum. -/
lemma E_post_H :
    (X ⋆ₗ U).E (fun p => (X.post U p).H) = X.H + U.H - (X ⋆ₗ U).H := by
  unfold H
  rw [E_post, E_conv]
  calc
    _ = X.E (fun x => U.E fun u =>
        X.info x + U.info u - (X ⋆ₗ U).info (x + u)) :=
      X.E_congr fun x hx => U.E_congr fun u hu => X.post_info U hx hu
    _ = _ := by simp only [E_sub, E_add, E_const]

lemma post_factors {p x : G} (hp : 0 < (X ⋆ₗ U).val p)
    (hx : 0 < (X.post U p).val x) : 0 < X.val x ∧ 0 < U.val (p - x) := by
  have h := mul_pos hp hx
  rw [post_weight] at h
  exact (mul_pos_iff.mp h).resolve_right fun hh => (X.nn _).not_gt hh.1

lemma conv_factors {z : G} (hz : 0 < (X ⋆ₗ Y).val z) :
    ∃ x y, 0 < X.val x ∧ 0 < Y.val y ∧ x + y = z := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < (X.post Y z).val x := by
    by_contra! h
    have hle := sum_nonpos (s := univ) fun i _ => h i
    rw [total] at hle
    norm_num at hle
  exact ⟨x, z - x, (X.post_factors Y hz hx).1, (X.post_factors Y hz hx).2,
    add_sub_cancel _ _⟩

lemma H_le_conv : X.H ≤ (X ⋆ₗ U).H := by
  have h : (U ⋆ₗ X).E (fun p => (U.post X p).H) ≤ U.H := by
    conv_rhs => unfold H; rw [← show (U ⋆ₗ X).E (fun p => (U.post X p).E U.info) =
      U.E U.info by rw [U.E_post X (fun _ => U.info)]; simp]
    exact E_mono _ fun p hp => cross _ _ fun _ hz => (U.post_factors X hp hz).1
  rw [E_post_H, conv_comm] at h
  linarith

/-- Adding independent noise can only decrease the entropy gain from a further summand. -/
lemma diminishing :
    (X ⋆ₗ (U ⋆ₗ V)).H + U.H ≤ (X ⋆ₗ U).H + (U ⋆ₗ V).H := by
  have key : (X ⋆ₗ U).E (fun p => (X.post U p).H) ≤
      (X ⋆ₗ (U ⋆ₗ V)).E (fun t => (X.post (U ⋆ₗ V) t).H) := by
    calc
      _ ≤ (X ⋆ₗ U).E (fun p => (X.post U p).E fun x =>
          V.E fun v => (X.post (U ⋆ₗ V) (p + v)).info x) := by
        refine E_mono _ fun p hp => ?_
        rw [E_comm]
        refine V.le_E fun v hv => cross _ _ fun x hx => ?_
        obtain ⟨hx', hu⟩ := X.post_factors U hp hx
        have h := X.post_pos (U ⋆ₗ V) hx' (U.conv_pos V hu hv)
        rwa [← add_assoc, add_sub_cancel] at h
      _ = _ := by
        unfold H
        rw [E_post X U (fun p x => V.E fun v => (X.post (U ⋆ₗ V) (p + v)).info x),
          E_post X (U ⋆ₗ V) (fun t => (X.post (U ⋆ₗ V) t).info)]
        simp only [E_conv, add_assoc]
  rw [E_post_H, E_post_H] at key
  linarith

lemma double_le :
    (X ⋆ₗ X).H + Y.H ≤ 2 * (X ⋆ₗ Y).H := by
  have h := X.diminishing Y X
  rw [Y.conv_comm X, ← conv_assoc] at h
  linarith [H_le_conv (X ⋆ₗ X) Y]

lemma E_pair_post (f : G → G → G → ℝ) :
    (X ⋆ₗ U).E (fun p => (Y ⋆ₗ V).E fun q =>
      (X.post U p ⋆ₗ Y.post V q).E (f p q)) =
    X.E (fun x => U.E fun u => Y.E fun y => V.E fun v => f (x + u) (y + v) (x + y)) := by
  simp only [E_conv (X.post U _) (Y.post V _)]
  calc
    _ = (X ⋆ₗ U).E (fun p => (X.post U p).E fun x =>
        (Y ⋆ₗ V).E fun q => (Y.post V q).E fun y => f p q (x + y)) :=
      E_congr _ fun p _ => E_comm _ _ _
    _ = _ := by
      rw [E_post X U (fun p x => (Y ⋆ₗ V).E fun q => (Y.post V q).E fun y =>
        f p q (x + y))]
      exact X.E_congr fun x _ => U.E_congr fun u _ =>
        Y.E_post V (fun q y => f (x + u) q (x + y))

/-- Observing both sums gives at least as much information about the first pair's
sum as observing their total. Compare the two posterior laws by Gibbs' inequality. -/
lemma coarsen :
    (X ⋆ₗ U).E (fun p => (Y ⋆ₗ V).E fun q => (X.post U p ⋆ₗ Y.post V q).H) ≤
      (X ⋆ₗ Y).H + (U ⋆ₗ V).H - (X ⋆ₗ U ⋆ₗ (Y ⋆ₗ V)).H := by
  have swap : X ⋆ₗ U ⋆ₗ (Y ⋆ₗ V) = X ⋆ₗ Y ⋆ₗ (U ⋆ₗ V) := by
    rw [conv_assoc, ← U.conv_assoc, U.conv_comm Y, conv_assoc, ← conv_assoc]
  rw [swap, ← E_post_H]
  calc
    _ ≤ (X ⋆ₗ U).E (fun p => (Y ⋆ₗ V).E fun q =>
        (X.post U p ⋆ₗ Y.post V q).E ((X ⋆ₗ Y).post (U ⋆ₗ V) (p + q)).info) := by
      refine E_mono _ fun p hp => E_mono _ fun q hq => cross _ _ fun z hz => ?_
      obtain ⟨x, y, hx, hy, rfl⟩ := conv_factors _ _ hz
      obtain ⟨hx', hu⟩ := X.post_factors U hp hx
      obtain ⟨hy', hv⟩ := Y.post_factors V hq hy
      have h := post_pos _ _ (X.conv_pos Y hx' hy') (U.conv_pos V hu hv)
      rwa [show x + y + (p - x + (q - y)) = p + q by abel] at h
    _ = _ := by
      rw [E_pair_post X Y U V (fun p q => ((X ⋆ₗ Y).post (U ⋆ₗ V) (p + q)).info)]
      unfold H
      rw [E_post, E_conv]
      refine X.E_congr fun x _ => ?_
      rw [E_comm]
      refine Y.E_congr fun y _ => ?_
      rw [E_conv]
      exact U.E_congr fun u _ => V.E_congr fun v _ => by rw [add_add_add_comm]

end Law
end KonyBohr
