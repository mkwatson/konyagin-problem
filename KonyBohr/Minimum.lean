/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Posterior

/-! # An entropy minimum stable under adding arbitrary independent inputs -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
namespace Law

variable {G : Type*} [Fintype G] (X Y : Law G)

/-- Laws supported on a specified set. -/
@[expose] def onSet (A : Finset G) : Set (Law G) := {X | ∀ x, 0 < X.val x → x ∈ A}

lemma compact_onSet (A : Finset G) : IsCompact (onSet A) := by
  have hs : IsCompact {f : G → ℝ | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1} := by
    refine (isCompact_Icc (a := 0) (b := 1)).of_isClosed_subset ?_ ?_
    · rw [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
        (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
    · intro f hf
      exact ⟨hf.1, fun i => (single_le_sum (f := f) (fun x _ => hf.1 x) (mem_univ i)).trans_eq
        hf.2⟩
  let _ : CompactSpace (Law G) := isCompact_iff_compactSpace.mp hs
  have eq : onSet A = {X : Law G | ∀ x, ∀ _ : x ∉ A, X.val x ≤ 0} := by
    ext X
    simp only [onSet, Set.mem_ofPred_eq]
    exact forall_congr' fun x => ⟨fun h hn => le_of_not_gt fun hp => hn (h hp),
      fun h hp => Classical.byContradiction fun hn => hp.not_ge (h hn)⟩
  simp only [eq, Set.ofPred_forall]
  exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_le ((continuous_apply x).comp continuous_subtype_val) continuous_const).isCompact

open scoped Pointwise

variable [DecidableEq G] {A : Finset G}

/-- The uniform law on a nonempty set. -/
@[expose] def uniform (hA : A.Nonempty) : Law G :=
  ⟨fun x => if x ∈ A then (A.card : ℝ)⁻¹ else 0, fun x => by dsimp; split <;> positivity, by
    have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    simp [hn]⟩

lemma uniform_on (hA : A.Nonempty) : uniform hA ∈ onSet A := by
  intro x hx
  by_contra h
  simp [uniform, h] at hx

lemma H_uniform (hA : A.Nonempty) : (uniform hA).H = log A.card := by
  unfold H
  rw [← (uniform hA).E_const (log A.card)]
  refine E_congr _ fun x hx => ?_
  simp [info, uniform, uniform_on hA x hx]

omit [DecidableEq G] in
lemma H_le_log (hX : X ∈ onSet A) (hA : A.Nonempty) : X.H ≤ log A.card := by
  classical
  refine (X.cross (uniform hA) ?_).trans (X.E_le fun x hx => ?_)
  · intro x hx
    have hpos : 0 < A.card := hA.card_pos
    simp only [uniform, ite_eq_left (hX x hx)]
    positivity
  · simp [info, uniform, hX x hx]

variable [AddCommGroup G]

lemma conv_on (hX : X ∈ onSet A) (hY : Y ∈ onSet A) : X ⋆ₗ Y ∈ onSet (A + A) := by
  intro z hz
  obtain ⟨x, y, hx, hy, rfl⟩ := X.conv_factors Y hz
  exact mem_add.mpr ⟨x, hX _ hx, y, hY _ hy, rfl⟩

/-- Entropic sum distance with a linear entropy reward. -/
@[expose] def F (a : ℝ) (X Y : Law G) := (X ⋆ₗ Y).H - (1 / 2 + a) * (X.H + Y.H)

omit [DecidableEq G] in
/-- Average minimality over the posterior pair, then coarsen the observation to
the total. The value of the minimum cancels from the two bounds. -/
lemma stable {a : ℝ} (hX : X ∈ onSet A) (hY : Y ∈ onSet A)
    (hmin : ∀ P ∈ onSet A, ∀ Q ∈ onSet A, F a X Y ≤ F a P Q) (U V : Law G) :
    F a (X ⋆ₗ U) (Y ⋆ₗ V) ≤ F a U V := by
  have h : F a X Y ≤ (X ⋆ₗ U).E (fun p => (Y ⋆ₗ V).E fun q =>
      F a (X.post U p) (Y.post V q)) := by
    refine le_E _ fun p hp => le_E _ fun q hq => hmin _ ?_ _ ?_
    · exact fun x hx => hX _ (X.post_factors U hp hx).1
    · exact fun y hy => hY _ (Y.post_factors V hq hy).1
  simp only [F, E_sub, E_mul, E_add, E_const, E_post_H] at h
  unfold F
  linarith only [h, X.coarsen Y U V]

/-- A minimizing pair beats the uniform pair and decreases the functional when added
to any pair of input laws, even if those inputs have support outside `A`. -/
lemma exists_minimum (hA : A.Nonempty) (a : ℝ) :
    ∃ X ∈ onSet A, ∃ Y ∈ onSet A, F a X Y ≤ log (A + A).card -
      (1 + 2 * a) * log A.card ∧
      ∀ U V, F a (X ⋆ₗ U) (Y ⋆ₗ V) ≤ F a U V := by
  let f (P : Law G × Law G) := F a P.1 P.2
  have hc : Continuous f := by
    unfold f F
    apply Continuous.sub
    · exact (continuous_H (G := G)).comp continuous_conv
    · apply Continuous.mul continuous_const
      exact ((continuous_H (G := G)).comp continuous_fst).add
        ((continuous_H (G := G)).comp continuous_snd)
  have h := uniform_on hA
  obtain ⟨P, hp, hm⟩ := ((compact_onSet A).prod (compact_onSet A)).exists_isMinOn
    (f := f) ⟨(uniform hA, uniform hA), h, h⟩ hc.continuousOn
  have bound (U : Law G) (hu : U ∈ onSet A) (V : Law G) (hv : V ∈ onSet A) :
      F a P.1 P.2 ≤ F a U V := hm (a := (U, V)) ⟨hu, hv⟩
  refine ⟨P.1, hp.1, P.2, hp.2, (bound _ h _ h).trans ?_, stable _ _ hp.1 hp.2 bound⟩
  unfold F
  rw [H_uniform]
  linarith only [H_le_log _ (conv_on _ _ h h) (hA.add hA)]

end Law
end KonyBohr
