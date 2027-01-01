/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Tuples
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! # Counting fibers and collisions -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {p m d k : ℕ} [Fact p.Prime]

variable {α β : Type}

/-- Count incidences by either coordinate. -/
lemma sum_card_filter_swap (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    ∑ x ∈ s, #{y ∈ t | P x y} = ∑ y ∈ t, #{x ∈ s | P x y} := by
  simp only [card_filter]
  exact sum_comm

/-- Translate the first entry so its image becomes the prescribed second entry.
Recording the original image makes this operation reversible. -/
lemma card_preimage_mul [Fintype α] [Fintype β]
    [AddCommGroup α] [AddCommGroup β] (f : α →+ β)
    (hf : Function.Surjective f) (P : β → Prop) [DecidablePred P] :
    #{x | P (f x)} * Fintype.card β ≤ Fintype.card α * #{y | P y} := by
  choose s hs using hf
  rw [← card_univ, ← card_univ, ← card_product, ← card_product]
  refine card_le_card_of_injOn (fun z => (z.1 + s (z.2 - f z.1), f z.1)) ?_ ?_
  · exact fun z hz => mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp (mem_product.mp hz).1).2⟩⟩
  · rintro ⟨x, a⟩ _ ⟨y, b⟩ _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have hab : a = b := by simpa [hs] using congrArg f h₁
    rw [hab, h₂] at h₁
    exact Prod.ext (add_right_cancel h₁) hab

/-- Independent rows give a surjection onto the space of prescribed outputs. -/
lemma tuple_mass (v : Fin k → Fin d → Fin m)
    (hv : LinearIndependent (ZMod p) (fun i => digitVector p (v i)))
    (ρ : ZMod p) (hρ : ρ ≠ 0) (I : Finset (ZMod p)) :
    #{g : Fin d → ZMod p | ∀ i, ρ * boxMap m g (v i) ∈ I} * p ^ k ≤ p ^ d * I.card ^ k := by
  let A : Matrix (Fin k) (Fin d) (ZMod p) := Matrix.of fun i => digitVector p (v i)
  let f := (ρ • A.mulVecLin).toAddMonoidHom
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨g, hg⟩ := LinearIndependent.mulVec_surjective (M := A) hv (ρ⁻¹ • b)
    exact ⟨g, show ρ • A.mulVec g = b by rw [hg, smul_inv_smul₀ hρ]⟩
  have he (g : Fin d → ZMod p) (i : Fin k) : f g i = ρ * boxMap m g (v i) :=
    congrArg (ρ * ·) (dotProduct_comm (digitVector p (v i)) g)
  have hi : #{y : Fin k → ZMod p | ∀ i, y i ∈ I} = I.card ^ k := by
    rw [show univ.filter (fun y : Fin k → ZMod p => ∀ i, y i ∈ I) =
        Fintype.piFinset (fun _ : Fin k => I) by ext; simp]
    simp [Fintype.card_piFinset]
  simpa only [he, hi, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    card_preimage_mul f hf (fun y => ∀ i, y i ∈ I)

/-- Equality at two different inputs imposes one nonzero linear equation. -/
lemma collision_mass (hmp : m ≤ p) (x y : Fin d → Fin m) (hxy : x ≠ y) :
    #{g : Fin d → ZMod p | boxMap m g x = boxMap m g y} * p ≤ p ^ d := by
  let v := digitVector p x - digitVector p y
  let f := (dotProductEquiv (ZMod p) (Fin d) v).toAddMonoidHom
  have hv : v ≠ 0 := sub_ne_zero.mpr ((digitVector_injective hmp).ne hxy)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hf : Function.Surjective f := by
    intro b
    exact ⟨Pi.single i (b / v i), by
      change v ⬝ᵥ Pi.single i (b / v i) = b
      rw [dotProduct_single, mul_div_cancel₀ _ hi]⟩
  have he (g : Fin d → ZMod p) : f g = boxMap m g x - boxMap m g y := by
    change v ⬝ᵥ g = _
    rw [dotProduct_comm, dotProduct_sub]
    rfl
  have hz : #{y : ZMod p | y = 0} = 1 := by
    rw [show univ.filter (fun y : ZMod p => y = 0) = {0} by ext; simp, card_singleton]
  simpa [hz, he, sub_eq_zero, Fintype.card_fun, ZMod.card] using
    card_preimage_mul f hf (fun y => y = 0)

/-- Bound the size of a set of rows by a lower bound on its row counts and a
uniform upper bound on the column counts of the entire incidence relation. -/
lemma card_many [Fintype α] (s : Finset α) (t : Finset β)
   
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] {L c : ℝ} {b B : ℕ}
    (hc : 0 ≤ c) (hl : ∀ x ∈ s, L ≤ c * #{y ∈ t | P x y})
    (hu : ∀ y ∈ t, #{x | P x y} * b ≤ B) :
    (s.card : ℝ) * L * b ≤ c * (t.card * (B : ℝ)) := by
  have he := sum_card_filter_swap s t P
  calc
    _ = (∑ _x ∈ s, L) * b := by simp
    _ ≤ (∑ x ∈ s, c * #{y ∈ t | P x y}) * b := by
      exact mul_le_mul_of_nonneg_right (sum_le_sum hl) (Nat.cast_nonneg _)
    _ = c * ↑(∑ y ∈ t, #{x ∈ s | P x y} * b) := by
      rw [← mul_sum, ← Nat.cast_sum, he, ← sum_mul, Nat.cast_mul, mul_assoc]
    _ ≤ c * ↑(∑ _y ∈ t, B) := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Nat.cast_le.mpr
      refine sum_le_sum fun y hy => le_trans (Nat.mul_le_mul_right _ ?_) (hu y hy)
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    _ = _ := by simp

open Classical in
/-- A collision contributes both orders of the pair. -/
lemma card_collisions (hmp : m ≤ p) (hsize : (m ^ d) ^ 2 < p) :
    2 * #{g : Fin d → ZMod p | ¬Function.Injective (boxMap m g)} < p ^ d := by
  let s := univ.filter fun g : Fin d → ZMod p => ¬Function.Injective (boxMap m g)
  let P (g : Fin d → ZMod p) (z : (Fin d → Fin m) × (Fin d → Fin m)) :=
    z.1 ≠ z.2 ∧ boxMap m g z.1 = boxMap m g z.2
  have hl (g) (hg : g ∈ s) : (2 : ℝ) ≤ 1 * #{z | P g z} := by
    have hn := (mem_filter.mp hg).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨x, y, he, hxy⟩ := hn
    have hsub : {(x, y), (y, x)} ⊆ univ.filter (P g) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [P, hxy, Ne.symm hxy, he]
    have hne : (x, y) ≠ (y, x) := fun h => hxy (Prod.mk.inj h).1
    rw [one_mul]
    simpa [hne] using (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have hu (z) (_ : z ∈ univ) : #{g | P g z} * p ≤ p ^ d := by
    by_cases h : z.1 = z.2
    · simp [P, h]
    · simpa [P, h] using collision_mass hmp z.1 z.2 h
  have h := card_many s univ P (by norm_num) hl hu
  simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    one_mul, ← pow_two] at h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnat : s.card * 2 * p ≤ (m ^ d) ^ 2 * p ^ d := by exact_mod_cast h
  have hlt := hnat.trans_lt (Nat.mul_lt_mul_of_pos_right hsize (pow_pos hp d))
  rw [mul_comm p, mul_comm s.card] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

end KonyObs
