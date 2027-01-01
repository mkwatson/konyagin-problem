/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyGap.Boxes
import KonyObs.Progression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Uniform counts for disjoint translates and the majority obstruction -/

public section

open Finset Real
open scoped Pointwise
open KonyBohr KonyObs

namespace KonyGap

/-! ## Concentration for independent draws -/

/-- A quadratic bound on the exponential gives a moment estimate linear in the mean. -/
lemma sum_exp_le {α : Type} [Fintype α] (f : α → ℝ) {M t a : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) (ht : |t| * M ≤ 1)
    (ha : ∑ x, f x = Fintype.card α * a) :
    ∑ x, exp (t * f x) ≤ Fintype.card α * exp ((t + t ^ 2 * M) * a) := by
  calc
    _ ≤ ∑ x, (1 + (t + t ^ 2 * M) * f x) := by
      refine sum_le_sum fun x _ => ?_
      obtain ⟨hnonneg, hbound⟩ := hf x
      have hx : |t * f x| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hnonneg]
        exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg t)).trans ht
      nlinarith [(le_abs_self _).trans (abs_exp_sub_one_sub_id_le hx),
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound hnonneg) (sq_nonneg t)]
    _ = Fintype.card α * ((t + t ^ 2 * M) * a + 1) := by
      rw [sum_add_distrib, ← mul_sum, ha, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity)

lemma sum_exp_draws {α : Type} [Fintype α] (r : ℕ) (f : α → ℝ) {M t a : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) (ht : |t| * M ≤ 1)
    (ha : ∑ x, f x = Fintype.card α * a) :
    ∑ g : Fin r → α, exp (t * ∑ i, f (g i)) ≤
      (Fintype.card α : ℝ) ^ r * exp ((t + t ^ 2 * M) * (r * a)) := by
  simp_rw [mul_sum, exp_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin r) x => exp (t * f x)), prod_const, card_univ,
    Fintype.card_fin]
  refine (pow_le_pow_left₀ (by positivity) (sum_exp_le f hf ht ha) r).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  exact le_of_eq (by ring_nf)

lemma exp_tail {α : Type} [Fintype α] (r : ℕ) (f : α → ℝ) {M t a d c : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) (ht : |t| * M ≤ 1)
    (ha : ∑ x, f x = Fintype.card α * a)
    (hd : d + (t + t ^ 2 * M) * (r * a) ≤ c) :
    exp d * (#{g : Fin r → α | c ≤ t * ∑ i, f (g i)} : ℝ) ≤ (Fintype.card α : ℝ) ^ r := by
  let S := univ.filter fun g : Fin r → α => c ≤ t * ∑ i, f (g i)
  let b := (t + t ^ 2 * M) * (r * a)
  apply le_of_mul_le_mul_right _ (exp_pos b)
  calc
    _ = ∑ _ ∈ S, exp (d + b) := by rw [sum_const, nsmul_eq_mul, exp_add]; unfold S; ring
    _ ≤ ∑ g ∈ S, exp (t * ∑ i, f (g i)) :=
      sum_le_sum fun _ hg => exp_le_exp.mpr (hd.trans (mem_filter.mp hg).2)
    _ ≤ ∑ g : Fin r → α, exp (t * ∑ i, f (g i)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (exp_pos _).le
    _ ≤ _ := sum_exp_draws r f hf ht ha

/-- Two exponential moments bound the number of draws with large relative error. -/
lemma card_deviation {α : Type} [Fintype α] (r : ℕ) (f : α → ℝ) {M θ a d : ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 M) (hM : 0 < M) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (ha : ∑ x, f x = Fintype.card α * a) (hd : 4 * d * M ≤ θ ^ 2 * (r * a)) :
    exp d * (#{g : Fin r → α | θ * (r * a) < |(∑ i, f (g i)) - r * a|} : ℝ) ≤
      2 * (Fintype.card α : ℝ) ^ r := by
  classical
  let μ := (r : ℝ) * a
  let t := θ / (2 * M)
  have ht : 0 < t := by unfold t; positivity
  have ht' : |t| * M ≤ 1 := by
    rw [abs_of_pos ht, show t * M = θ / 2 by unfold t; field_simp]
    linarith
  let E (u : ℝ) := univ.filter fun g : Fin r → α => d + (u + u ^ 2 * M) * μ ≤
    u * ∑ i, f (g i)
  have he (u : ℝ) (hu : |u| * M ≤ 1) :
      exp d * (E u).card ≤ (Fintype.card α : ℝ) ^ r := exp_tail r f hf hu ha le_rfl
  have hb : d + t ^ 2 * M * μ ≤ t * (θ * μ) := by
    unfold t μ
    field_simp
    linarith
  have hs : univ.filter (fun g : Fin r → α => θ * (r * a) < |(∑ i, f (g i)) - r * a|) ⊆
      E t ∪ E (-t) := by
    intro g hg
    have hdev : θ * μ < |(∑ i, f (g i)) - μ| := (mem_filter.mp hg).2
    rcases lt_abs.mp hdev with h | h
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      change θ * μ < (∑ i, f (g i)) - μ at h
      linarith [mul_lt_mul_of_pos_left h ht]
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      linarith [mul_lt_mul_of_pos_left h ht]
  refine (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))) (exp_pos d).le).trans ?_
  rw [Nat.cast_add, mul_add, two_mul]
  exact add_le_add (he t ht') (he (-t) (by rwa [abs_neg]))

lemma card_exceptional_union {α Ω : Type} [DecidableEq Ω]
    (s : Finset α) (E : α → Finset Ω) {c b : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ s, c * (E a).card ≤ b) :
    c * (s.biUnion E).card ≤ (s.card : ℝ) * b := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) hc).trans ?_
  rw [Nat.cast_sum, mul_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum h

lemma card_biUnion_budget {α Ω : Type} [DecidableEq Ω] (s : Finset α) (E : α → Finset Ω)
    {a b c : ℕ} (hc : 0 < c) (hs : 4 * s.card * b ≤ c)
    (he : ∀ i ∈ s, (E i).card * c ≤ a * b) : 4 * (s.biUnion E).card ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ ≤ 4 * (∑ i ∈ s, (E i).card) * c := by gcongr; exact card_biUnion_le
    _ = 4 * ∑ i ∈ s, (E i).card * c := by rw [← sum_mul, mul_assoc]
    _ ≤ 4 * ∑ _ ∈ s, a * b := Nat.mul_le_mul_left _ (sum_le_sum he)
    _ = a * (4 * s.card * b) := by rw [sum_const, smul_eq_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs

variable {p : ℕ} [Fact p.Prime]

/-! ## Disjoint translates with simultaneous interval estimates -/

lemma few_repeats (B : Finset (ZMod p)) {r : ℕ} (hr : 4 * r ^ 2 * (B - B).card ≤ p) :
    ∃ E : Finset (Fin r → ZMod p), 4 * E.card ≤ p ^ r ∧
      ∀ g ∉ E, ∀ i j, i ≠ j → g i - g j ∉ B - B := by
  let s := univ.filter fun z : Fin r × Fin r => z.1 ≠ z.2
  let D (z : Fin r × Fin r) := univ.filter fun g : Fin r → ZMod p => g z.1 - g z.2 ∈ B - B
  refine ⟨s.biUnion D, ?_, fun g hg i j h he => hg (mem_biUnion.mpr
    ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩)⟩
  have hs : s.card ≤ r ^ 2 := by simpa [sq] using card_le_univ s
  refine card_biUnion_budget s D (Fact.out : p.Prime).pos
    (le_trans (by gcongr) hr) ?_
  intro z hz
  let ev := Pi.evalAddMonoidHom (fun _ : Fin r => ZMod p)
  have hne : z.2 ≠ z.1 := Ne.symm (mem_filter.mp hz).2
  have hf : Function.Surjective (ev z.1 - ev z.2) := by
    intro x
    exact ⟨Pi.single z.1 x, by simp [ev, hne]⟩
  simpa [D, ev, ZMod.card, Fintype.card_fun] using
    card_preimage_mul _ hf (fun y => y ∈ B - B)

lemma few_in_box (B : Finset (ZMod p)) {r : ℕ} (hr : 4 * r * B.card ≤ p) :
    ∃ E : Finset (Fin r → ZMod p), 4 * E.card ≤ p ^ r ∧
      ∀ g ∉ E, Disjoint B (univ.image g) := by
  let D (i : Fin r) := univ.filter fun g : Fin r → ZMod p => g i ∈ B
  refine ⟨univ.biUnion D, ?_, ?_⟩
  · refine card_biUnion_budget _ _ (Fact.out : p.Prime).pos (by simpa using hr :
      4 * (univ : Finset (Fin r)).card * B.card ≤ p) ?_
    intro i _
    let ev := Pi.evalAddMonoidHom (fun _ : Fin r => ZMod p) i
    have hf : Function.Surjective ev := fun x => ⟨fun _ => x, rfl⟩
    simpa [D, ev, ZMod.card, Fintype.card_fun] using card_preimage_mul _ hf (fun y => y ∈ B)
  · intro g hg
    rw [disjoint_left]
    intro x hx hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    exact hg (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hx⟩⟩)

/-- For disjoint translates, counting with multiplicity counts distinct sums. -/
lemma mixed_counts (B : Finset (ZMod p)) (hB : B.Nonempty) {r : ℕ}
    (g : Fin r → ZMod p) (hg : ∀ i j, i ≠ j → g i - g j ∉ B - B) :
    let R := univ.image g
    R.card = r ∧ (B + R).card = B.card * r ∧
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t w,
        ((B + R).image (ρ * ·) ∩ cyclicInterval t w).card =
          ∑ i, (B.image (ρ * ·) ∩ cyclicInterval (t - ρ * g i) w).card := by
  let D (i : Fin r) := B.image (g i + ·)
  have he : B + univ.image g = univ.biUnion D := by
    ext x
    simp only [mem_add, mem_image, mem_univ, true_and, mem_biUnion, D]
    constructor
    · rintro ⟨y, hy, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, y, hy, add_comm _ _⟩
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨y, hy, g i, ⟨i, rfl⟩, add_comm _ _⟩
  have hd : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint D := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hi hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
    obtain ⟨b, hb, h⟩ := mem_image.mp hj
    exact hg i j hij (mem_sub.mpr ⟨b, hb, a, ha, by linear_combination h⟩)
  have hinj : Function.Injective g := by
    obtain ⟨b, hb⟩ := hB
    intro i j h
    by_contra hij
    exact hg i j hij (mem_sub.mpr ⟨b, hb, b, hb, by rw [h, sub_self, sub_self]⟩)
  dsimp only
  rw [he, card_image_of_injective _ hinj, card_biUnion hd]
  refine ⟨by simp, ?_, ?_⟩
  · simp only [D, card_image_of_injective _ (add_right_injective _), sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  intro ρ hρ t w
  rw [biUnion_image, biUnion_inter, card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [← inter_card_as_filter B (mul_right_injective₀ hρ) t (g i) w]
    unfold D
    rw [image_image, ← filter_mem_eq_inter, filter_image, card_image_of_injective]
    · rfl
    exact (mul_right_injective₀ hρ).comp (add_right_injective _)
  · intro i hi j hj hij
    apply Disjoint.mono inter_subset_left inter_subset_left
    rw [disjoint_iff_inter_eq_empty, ← image_inter _ _ (mul_right_injective₀ hρ),
      disjoint_iff_inter_eq_empty.mp (hd hi hj hij), image_empty]

lemma card_bad_counts {r w : ℕ} (hw : 0 < w) (B : Finset (ZMod p)) {M θ : ℝ}
    (hM : 0 < M) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hload : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
      ((B.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M)
    (hsize : 4 * (8 * log (p : ℝ)) * M ≤ θ ^ 2 * (r * ((B.card : ℝ) * w / p))) :
    ∃ E : Finset (Fin r → ZMod p), 4 * E.card ≤ p ^ r ∧ ∀ g ∉ E,
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p, ∀ ℓ ∈ Icc w (min p (2 * w)),
        let μ := (r : ℝ) * (B.card * (ℓ : ℝ) / p)
        |(∑ i, ((B.image (ρ * ·) ∩ cyclicInterval (t - ρ * g i) ℓ).card : ℝ)) - μ| ≤ θ * μ := by
  let s := ((univ.erase (0 : ZMod p)) ×ˢ (univ : Finset (ZMod p))) ×ˢ Icc w (min p (2 * w))
  let f (z : (ZMod p × ZMod p) × ℕ) (x : ZMod p) :=
    ((B.image (z.1.1 * ·) ∩ cyclicInterval (z.1.2 - z.1.1 * x) z.2).card : ℝ)
  let a (ℓ : ℕ) := (B.card : ℝ) * ℓ / p
  let E (z : (ZMod p × ZMod p) × ℕ) := univ.filter fun g : Fin r → ZMod p =>
    θ * (r * a z.2) < |(∑ i, f z (g i)) - r * a z.2|
  have hp := (Fact.out : p.Prime).pos
  have hb (z) (hz : z ∈ s) :
      exp (8 * log (p : ℝ)) * (E z).card ≤ 2 * (p : ℝ) ^ r := by
    obtain ⟨hu, hℓ⟩ := mem_product.mp hz
    have hρ := (mem_erase.mp (mem_product.mp hu).1).1
    obtain ⟨hl, hle⟩ := mem_Icc.mp hℓ
    obtain ⟨hlp, hlw⟩ := le_min_iff.mp hle
    have hf (x) : f z x ∈ Set.Icc 0 M := by
      refine ⟨Nat.cast_nonneg _, le_trans ?_ (hload z.1.1 hρ (z.1.2 - z.1.1 * x))⟩
      exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _)
        (image_subset_image (range_mono (by omega)))))
    have ha : ∑ x, f z x = Fintype.card (ZMod p) * a z.2 := by
      let e := (Equiv.mulLeft₀ _ hρ).trans (Equiv.subLeft z.1.2)
      let A := B.image (z.1.1 * ·)
      have he : ∑ x, f z x = ∑ y, ((A ∩ cyclicInterval y z.2).card : ℝ) :=
        Fintype.sum_equiv e _ _ fun _ => rfl
      rw [he, ← Nat.cast_sum, sum_inter_cyclicInterval A hlp, ZMod.card]
      unfold a A
      rw [card_image_of_injective _ (mul_right_injective₀ hρ), Nat.cast_mul,
        mul_div_cancel₀ _ (by positivity)]
    have hd : 4 * (8 * log (p : ℝ)) * M ≤ θ ^ 2 * (r * a z.2) :=
      hsize.trans (by unfold a; gcongr)
    simpa only [ZMod.card] using card_deviation r _ hf hM hθ hθ' ha hd
  refine ⟨s.biUnion E, ?_, ?_⟩
  · have he := card_exceptional_union s E (exp_pos _).le hb
    have hs : s.card ≤ p ^ 3 := by
      have hc : (Icc w (min p (2 * w))).card ≤ p := by rw [Nat.card_Icc]; omega
      have hu : (univ.erase (0 : ZMod p)).card ≤ p := by
        simp [ZMod.card]
      simp only [s, card_product, card_univ, ZMod.card, pow_succ, pow_zero, one_mul]
      gcongr
    have hx : exp (8 * log (p : ℝ)) = (p : ℝ) ^ 8 := by
      rw [show (8 : ℝ) = ↑(8 : ℕ) by norm_num, exp_nat_mul, exp_log (by positivity)]
    rw [hx] at he
    have hp' : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hu : 8 * s.card ≤ p ^ 8 := by
      calc
        _ ≤ p ^ 5 * p ^ 3 := Nat.mul_le_mul
          (le_trans (by decide : 8 ≤ 2 ^ 5) (Nat.pow_le_pow_left hp' _)) hs
        _ = _ := by rw [← pow_add]
    have hn : p ^ 8 * (s.biUnion E).card ≤ s.card * (2 * p ^ r) := by exact_mod_cast he
    by_cases h : s.card = 0
    · simp [card_eq_zero.mp h]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * s.card by positivity)
    calc
      _ = 8 * s.card * (s.biUnion E).card := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hu).trans (hn.trans (by ring_nf; rfl))
  · intro g hg ρ hρ t ℓ hℓ
    exact le_of_not_gt fun he => hg (mem_biUnion.mpr ⟨((ρ, t), ℓ),
      mem_product.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hρ, mem_univ _⟩, mem_univ _⟩, hℓ⟩,
      mem_filter.mpr ⟨mem_univ _, he⟩⟩)

/-- Reserve a fourth exceptional set `E` for restrictions on the shifts themselves. -/
lemma exists_good_translates {r w : ℕ} (hw : 0 < w) (B : Finset (ZMod p))
    (hB : B.Nonempty) {M θ : ℝ} (hM : 0 < M) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hload : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
      ((B.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M)
    (hsize : 4 * (8 * log (p : ℝ)) * M ≤ θ ^ 2 * (r * ((B.card : ℝ) * w / p)))
    (hrep : 4 * r ^ 2 * (B - B).card ≤ p) (havoid : 4 * r * B.card ≤ p)
    (E : Finset (Fin r → ZMod p)) (hE : 4 * E.card < p ^ r) :
    ∃ g ∉ E, let R := univ.image g
      Disjoint B R ∧ R.card = r ∧ (B + R).card = B.card * r ∧
        ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p, ∀ ℓ ∈ Icc w (min p (2 * w)),
          let μ := (r : ℝ) * (B.card * (ℓ : ℝ) / p)
          |(((B + R).image (ρ * ·) ∩ cyclicInterval t ℓ).card : ℝ) - μ| ≤ θ * μ := by
  obtain ⟨U, hu, hu'⟩ := few_repeats B hrep
  obtain ⟨V, hv, hv'⟩ := few_in_box B havoid
  obtain ⟨W, hw', hw''⟩ := card_bad_counts hw B hM hθ hθ' hload hsize
  have hc : (E ∪ U ∪ V ∪ W).card < (univ : Finset (Fin r → ZMod p)).card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    linarith [card_union_le E U, card_union_le (E ∪ U) V, card_union_le (E ∪ U ∪ V) W]
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [notMem_union] at hg
  obtain ⟨hr, hd, he⟩ := mixed_counts B hB g (hu' g hg.1.1.2)
  refine ⟨g, hg.1.1.1, hv' g hg.1.2, hr, hd, fun ρ hρ t ℓ hℓ => ?_⟩
  rw [he ρ hρ t ℓ, Nat.cast_sum]
  exact hw'' g hg.2 ρ hρ t ℓ hℓ

lemma avoid_cost {B : Finset (ZMod p)} {r H : ℕ} (hB : B.Nonempty)
    (hH : (B + B).card ≤ H) (hsize : 4 * r ^ 2 * H ^ 2 ≤ B.card * p) :
    4 * r ^ 2 * (B - B).card ≤ p ∧ 4 * r * B.card ≤ p := by
  have hb := card_pos.mpr hB
  have hB' : B.card ≤ H := by
    obtain ⟨b, h⟩ := hB
    rw [← card_add_singleton B b]
    exact (card_le_card (add_subset_add_left (singleton_subset_iff.mpr h))).trans hH
  have ht := ruzsa_triangle_inequality_sub_add_add B B B
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hb
    rw [mul_assoc, mul_comm p]
    refine le_trans ?_ hsize
    rw [sq H]
    exact Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul hH hH))
  · apply Nat.le_of_mul_le_mul_right _ hb
    rw [mul_assoc, mul_comm p]
    refine le_trans ?_ hsize
    rw [sq H]
    gcongr
    exact Nat.le_self_pow (by decide) _

lemma count_translates (B R : Finset (ZMod p)) {ρ : ZMod p} (hρ : ρ ≠ 0)
    {M : ℝ} {w : ℕ} (hI : ∀ t, ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (t : ZMod p) :
    (((B + R).image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ R.card * M := by
  let D (x : ZMod p) := B.image (x + ·)
  have he : B + R = R.biUnion D := by
    ext x
    simp only [mem_add, D, mem_biUnion, mem_image]
    exact ⟨by rintro ⟨b, hb, r, hr, rfl⟩; exact ⟨r, hr, b, hb, add_comm _ _⟩,
      by rintro ⟨r, hr, b, hb, rfl⟩; exact ⟨b, hb, r, hr, add_comm _ _⟩⟩
  rw [he, biUnion_image, biUnion_inter]
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ => ?_
  have hi := mul_right_injective₀ hρ
  have h := hI (t - ρ * x)
  rw [← inter_card_as_filter B hi t x w] at h
  unfold D
  rw [image_image, ← filter_mem_eq_inter, filter_image,
    card_image_of_injective _ (hi.comp (add_right_injective x))]
  exact h

lemma upper_insert {F : Finset (ZMod p)} {z : ZMod p} (ρ : ZMod p) (I : Finset (ZMod p)) :
    ((insert z F).image (ρ * ·) ∩ I).card ≤ (F.image (ρ * ·) ∩ I).card + 1 := by
  rw [← union_singleton]
  exact (card_dilate_inter_union F {z} I ρ).trans
    (Nat.add_le_add_left ((card_le_card inter_subset_left).trans (by simp)) _)

/-! ## Recomputing the gap after deletion -/

/-- Keep every translate except possibly part of one, leaving room for the final point. -/
lemma trim_last {B R : Finset (ZMod p)} {n : ℕ} (hn : 0 < n)
    (hR : (B + R).card = B.card * R.card) (hlo : n ≤ B.card * R.card)
    (hhi : B.card * R.card < n + B.card) :
    ∃ F ⊆ B + R, F.card = n - 1 ∧ ∃ x, B + R ⊆ F ∪ (B + {x}) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < R.card by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hlo
    omega)
  have hle : (B + R.erase x).card ≤ n - 1 := by
    refine card_add_le.trans ?_
    rw [card_erase_of_mem hx, Nat.mul_sub, mul_one]
    omega
  obtain ⟨F, hf, hs, hc⟩ := exists_subsuperset_card_eq (add_subset_add_left (erase_subset x R))
    hle (by omega : n - 1 ≤ (B + R).card)
  refine ⟨F, hs, hc, x, ?_⟩
  intro y hy
  obtain ⟨b, hb, r, hr, rfl⟩ := mem_add.mp hy
  by_cases he : r = x
  · exact mem_union_right _ (add_mem_add hb (mem_singleton.mpr he))
  · exact mem_union_left _ (hf (add_mem_add hb (mem_erase.mpr ⟨he, hr⟩)))

lemma majority_margin {X θ μ f n : ℝ} (hx : 1 < X) (hθ : θ = 1 / (8 * X))
    (hμ : 0 < μ) (hf : (1 + 1 / X) * n < 2 * f) (hn : 0 ≤ n) :
    (n - f) * ((1 + 2 * θ) * μ) < f * ((1 - 2 * θ) * μ) := by
  subst θ
  rw [← mul_assoc, ← mul_assoc, mul_lt_mul_iff_left₀ hμ]
  have hX : 0 < X := by linarith
  field_simp at hf ⊢
  linarith

lemma trim_counts {B R F : Finset (ZMod p)} {M μ θ : ℝ} {w : ℕ} {z x ρ : ZMod p}
    (hρ : ρ ≠ 0) (hf : F ⊆ B + R) (hsub : B + R ⊆ F ∪ (B + {x}))
    (hload : ∀ t, ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (herror : M + 1 ≤ θ * μ) (t : ZMod p)
    (hd : |(((B + R).image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) - μ| ≤ θ * μ) :
    (((insert z F).image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ∈
      Set.Icc ((1 - 2 * θ) * μ) ((1 + 2 * θ) * μ) := by
  let I := cyclicInterval t w
  have hsmall := count_translates B {x} hρ hload t
  rw [card_singleton, Nat.cast_one, one_mul] at hsmall
  have hl := (card_le_card (inter_subset_inter (image_subset_image hsub)
    (Subset.refl I))).trans (card_dilate_inter_union _ _ I ρ)
  have hu := (upper_insert (F := F) (z := z) ρ I).trans (Nat.add_le_add_right
    (card_le_card (inter_subset_inter (image_subset_image hf) (Subset.refl I))) 1)
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hl' hu'
  unfold I at hl' hu'
  have hle := (Nat.cast_le (α := ℝ)).mpr (card_le_card (inter_subset_inter
    (image_subset_image (f := (ρ * ·)) (subset_insert z F)) (Subset.refl (cyclicInterval t w))))
  rw [abs_le] at hd
  constructor <;> linarith [show (0 : ℝ) ≤ M from (Nat.cast_nonneg _).trans hsmall]

lemma variance_budget {X μ M : ℝ} (hx : 1 < X) (hM : 0 < M)
    (hsize : 4096 * X ^ 3 * (M + 1) ≤ μ) :
    4 * (8 * X) * M ≤ (1 / (8 * X)) ^ 2 * μ ∧ M + 1 ≤ 1 / (8 * X) * μ := by
  have hp : 0 < X := by linarith
  constructor
  · field_simp
    nlinarith [show 0 ≤ X ^ 3 * M by positivity, show 0 ≤ X ^ 3 by positivity]
  · field_simp
    have h := pow_le_pow_right₀ hx.le (by decide : 1 ≤ 3)
    rw [pow_one] at h
    nlinarith [mul_le_mul_of_nonneg_right h hM.le, show 0 ≤ X ^ 3 * M by positivity]

/-- Uniform interval counts on the translates give one set that works for all deletions
above the stated retention threshold. -/
lemma majority_of_box {n r w H : ℕ} {M U V : ℝ} (hp : 2 < p)
    (hn : n ^ 2 < p) (hn' : 0 < n) (hx : 1 < log (p : ℝ)) (hM : 0 < M)
    (B : Finset (ZMod p)) (hB : 0 ∈ B) (hH : (B + B).card ≤ H)
    (hlo : n ≤ B.card * r) (hhi : B.card * r < n + B.card)
    (hw : w ∈ Icc 1 p) (hcost : 4 * r ^ 2 * H ^ 2 ≤ B.card * p)
    (hD : (H : ℝ) * (r + 2 : ℝ) ^ 2 ≤ V) (hU : (r + 2 : ℝ) * M ≤ U)
    (hload : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
      ((B.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M)
    (hsize : let X := log (p : ℝ)
             let μ := (r : ℝ) * (B.card * (w : ℝ) / p)
             4096 * X ^ 3 * (M + 1) ≤ μ) :
    ∃ A : Finset (ZMod p), A.card = n ∧ ((A + A).card : ℝ) ≤ V ∧
      (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
      ∀ F ⊆ A, (1 + 1 / log (p : ℝ)) * n < 2 * (F.card : ℝ) →
        ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap F S ρ → (S.card : ℝ) ≤ U := by
  let X := log (p : ℝ)
  let μ := (r : ℝ) * (B.card * (w : ℝ) / p)
  let θ := 1 / (8 * X)
  have hX : 0 < X := by unfold X; linarith
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1 := (div_le_one (by positivity : 0 < 8 * X)).mpr (by unfold X; linarith)
  obtain ⟨hv, he⟩ := variance_budget hx hM hsize
  have hμ : 0 < μ := lt_of_lt_of_le (by positivity : 0 < 4096 * X ^ 3 * (M + 1)) hsize
  have hb : B.Nonempty := ⟨0, hB⟩
  obtain ⟨hc, ha⟩ := avoid_cost hb hH hcost
  obtain ⟨hw', hwp⟩ := mem_Icc.mp hw
  obtain ⟨g, _, _, hr, hd, hi⟩ := exists_good_translates hw' B hb hM ht ht'
    hload hv hc ha ∅ (by simpa using pow_pos (Fact.out : p.Prime).pos r)
  let R := univ.image g
  change R.card = r at hr
  change (B + R).card = B.card * r at hd
  obtain ⟨F, hf, hF, x, hsub⟩ := trim_last hn' (hd.trans (by rw [hr])) (by rwa [hr]) (by rwa [hr])
  obtain ⟨z, hz, hu⟩ := exists_unique_double hp F
    ((Nat.pow_le_pow_left (show F.card ≤ n by omega) 2).trans_lt hn)
  let A := insert z F
  have hA : A.card = n := by unfold A; rw [card_insert_of_notMem hz]; omega
  let T := insert z R
  have hAT : A ⊆ B + T := by
    refine insert_subset ?_ (hf.trans (add_subset_add_left (subset_insert z R)))
    exact mem_add.mpr ⟨0, hB, z, mem_insert_self _ _, zero_add z⟩
  have hT : (T.card : ℝ) ≤ r + (2 : ℝ) := by
    exact_mod_cast (show T.card ≤ r + 2 from (card_insert_le _ _).trans (by omega))
  refine ⟨A, hA, ?_, ⟨z, mem_insert_self _ _, hu⟩, ?_⟩
  · refine (Nat.cast_le.mpr (card_sumset_of_subset hAT)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    exact le_trans (by gcongr) hD
  intro G hG hmajor ρ hρ S hs hg
  have hinj := mul_right_injective₀ hρ
  refine card_le_of_fitsGap (w := w) hinj (le_trans (by positivity) hU) ?_ ?_ hs hg
  · intro t
    exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter (image_subset_image hAT)
      (Subset.refl _)))).trans ((count_translates B T hρ (hload ρ hρ) t).trans
        ((mul_le_mul_of_nonneg_right hT hM.le).trans hU))
  · have hshort (u) : ((B.image (ρ * ·) ∩ cyclicInterval u w).card : ℝ) ≤ M := by
      refine le_trans ?_ (hload ρ hρ u)
      exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (Subset.refl _)
        (image_subset_image (range_mono (by omega)))))
    have hmargin := majority_margin hx rfl hμ hmajor (Nat.cast_nonneg _)
    rw [← hA] at hmargin
    exact majority_hit hG hinj (fun t => trim_counts hρ hf hsub hshort he t
      (hi ρ hρ t w (mem_Icc.mpr ⟨le_rfl, le_min hwp (by omega)⟩))) hmargin

/-! ## Choosing the number of whole translates -/

lemma dense_box {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hsize : (m ^ d) ^ 2 < p) (hh : 2 * m ^ d ≤ p) {K : ℝ}
    (hK : 10 * (log (m : ℝ) + 1) ≤ K) (hx : 1 < log (p : ℝ)) :
    ∃ B : Finset (ZMod p), 0 ∈ B ∧ B.card = m ^ d ∧ (B + B).card ≤ (2 * m - 1) ^ d ∧
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
        ((B.image (ρ * ·) ∩ cyclicInterval t (2 * (p / m ^ d) + 1)).card : ℝ) ≤
          exp (K * √(log (p : ℝ))) := by
  classical
  have hmp := (Nat.le_self_pow (by omega : d ≠ 0) m).trans (show m ^ d ≤ p by omega)
  let E := K * √(log (p : ℝ))
  let D := overloaded m d p (m ^ d) E
  have ha : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm)
  have hs : 1 ≤ √(log (p : ℝ)) := by
    nlinarith [sq_sqrt (show 0 ≤ log (p : ℝ) by linarith), sqrt_nonneg (log (p : ℝ))]
  have hE : 10 * (log (m : ℝ) + 1) ≤ E := by unfold E; nlinarith
  have ho : 4 * D.card ≤ p ^ d := by
    apply card_overloaded hm hmp le_rfl hh
    refine ⟨E / 2, by linarith, by linarith, ?_⟩
    rw [Nat.cast_pow, div_self (by positivity), log_one, add_zero]
    have hcoef : 2 * log (m : ℝ) ≤ (K / 2) ^ 2 := by
      nlinarith [sq_nonneg (K - 1)]
    calc
      _ ≤ (K / 2) ^ 2 * log (p : ℝ) := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right hcoef (by linarith)
      _ = E / 2 * (E / 2) := by
        rw [show E / 2 = K / 2 * √(log (p : ℝ)) by unfold E; ring, ← sq, mul_pow,
          sq_sqrt (by linarith)]
  let bad := univ.filter fun g : Fin d → ZMod p => ¬Function.Injective (boxMap m g)
  have hc : 2 * bad.card < p ^ d := card_collisions hmp hsize
  have hu : (bad ∪ D).card < (univ : Finset (Fin d → ZMod p)).card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hu
  rw [notMem_union] at hg
  have hi : Function.Injective (boxMap m g) :=
    of_not_not fun he => hg.1 (mem_filter.mpr ⟨mem_univ _, he⟩)
  have hm₀ : NeZero m := ⟨by omega⟩
  refine ⟨univ.image (boxMap m g), mem_image.mpr ⟨0, mem_univ _, ?_⟩, ?_, ?_,
    fun _ hρ t => load_of_not_overloaded hg.2 hρ t le_rfl⟩
  · simp [boxMap, digitVector, dotProduct]
  · rw [card_image_of_injective _ hi]; simp
  · rw [box_sumset hm]
    exact card_image_le.trans (by simp)

lemma ceil_ratio {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    ∃ r : ℕ, 0 < r ∧ n ≤ b * r ∧ b * r < n + b := by
  refine ⟨(n - 1) / b + 1, Nat.succ_pos _, ?_, ?_⟩
  · have := Nat.lt_mul_div_succ (n - 1) hb
    omega
  · rw [mul_add, mul_one, mul_comm b]
    have := Nat.div_mul_le_self (n - 1) b
    omega

lemma budget_product {n b r H : ℕ} {s : ℝ} (hn : n ^ 2 < p) (hb : 0 < b)
    (hr : 0 < r) (hH : 0 < H) (hL : 100 * s ≤ log (n : ℝ)) (hs : 100 ≤ s)
    (hB : log (n : ℝ) - 5 * s ≤ log (b : ℝ))
    (hD : log (H : ℝ) ≤ log (n : ℝ) + 4 * s)
    (hR : log (r : ℝ) ≤ 10 * s) : 4 * r ^ 2 * H ^ 2 ≤ b * p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn' : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hL; linarith
  have hx := log_lt_log (by positivity : 0 < (n : ℝ) ^ 2) (by exact_mod_cast hn : (n : ℝ) ^ 2 < p)
  rw [log_pow] at hx
  have ht : 4 * (r : ℝ) ^ 2 * H ^ 2 ≤ (b : ℝ) * p := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
    norm_num at hx ⊢
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 4)]
  exact_mod_cast ht

lemma mean_lower {p b r H : ℕ} (hp : 0 < p) (hH : 0 < H) (hh : 2 * H ≤ p)
    {T : ℝ} (ht : 0 ≤ T) (h : 2 * T * H ≤ (r : ℝ) * b) :
    T ≤ (r : ℝ) * (b * (↑(p / H) : ℝ) / p) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ T * (2 * H * (↑(p / H) : ℝ)) := mul_le_mul_of_nonneg_left (width_estimates hH hh).1 ht
    _ = 2 * T * H * (↑(p / H) : ℝ) := by ring
    _ ≤ _ := by rw [← mul_assoc (r : ℝ)]; gcongr

lemma majority_digits {m n : ℕ} {δ E : ℝ} (hn : 0 < n) (hm : 2 ≤ m)
    (ha : 2 ≤ log (m : ℝ) * δ) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 100)
    (hmE : 10 * log (m : ℝ) ≤ E) (he : 100 ≤ E) (he' : E ≤ δ * log (n : ℝ)) :
    ∃ d : ℕ, 1 ≤ d ∧ log (n : ℝ) - 5 * E ≤ log ((m : ℝ) ^ d) ∧
      log ((m : ℝ) ^ d) ≤ log (n : ℝ) - 4 * E ∧
      log ((↑(2 * m - 1) : ℝ) ^ d) ≤ log (n : ℝ) + δ * log (n : ℝ) := by
  let L := log (n : ℝ)
  let a := log (m : ℝ)
  have hL : 0 ≤ L := log_nonneg (by exact_mod_cast hn)
  have ha' : 0 < a := log_pos (by exact_mod_cast hm)
  have hs : 100 * E ≤ L := by change E ≤ δ * L at he'; nlinarith
  let d := ⌊(L - 4 * E) / a⌋₊
  have hd : (d : ℝ) * a ≤ L - 4 * E := (le_div_iff₀ ha').mp (Nat.floor_le (by
    exact div_nonneg (by linarith) ha'.le))
  have hd' : L - 4 * E < (d + 1 : ℝ) * a := (div_lt_iff₀ ha').mp (Nat.lt_floor_add_one _)
  change 10 * a ≤ E at hmE
  have hpos : 1 ≤ d := by
    by_contra! h
    rw [show d = 0 by omega, Nat.cast_zero] at hd'
    linarith
  refine ⟨d, hpos, ?_, ?_, log_box hm ha hδ (by linarith only [hmE, he']) hsmall ?_⟩
  · rw [log_pow]
    change L - 5 * E ≤ (d : ℝ) * a
    linarith
  · rwa [log_pow]
  · change (d : ℝ) * a ≤ L + 1 + a
    linarith

lemma translates_log {n b r : ℕ} {E : ℝ} (hn : 0 < n) (hb : 0 < b) (hr : 0 < r)
    (hlo : n ≤ b * r) (hhi : b * r < n + b) (he : 100 ≤ E)
    (hb' : log (n : ℝ) - 5 * E ≤ log (b : ℝ))
    (hb'' : log (b : ℝ) ≤ log (n : ℝ) - 4 * E) :
    4 * E ≤ log (r : ℝ) ∧ log (r : ℝ) ≤ 6 * E := by
  have hm : log (n : ℝ) ≤ log (b : ℝ) + log (r : ℝ) := by
    rw [← log_mul (by positivity) (by positivity), log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast hlo
  have hbn : b ≤ n := by
    have : (b : ℝ) ≤ n := (log_le_log_iff (by positivity) (by positivity)).mp (by linarith)
    exact_mod_cast this
  have ht : log (b : ℝ) + log (r : ℝ) ≤ log 2 + log (n : ℝ) := by
    rw [← log_mul (by positivity) (by positivity), ← log_mul (by norm_num) (by positivity),
      log_le_log_iff (by positivity) (by positivity)]
    exact_mod_cast (show b * r ≤ 2 * n by omega)
  constructor <;> linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]

lemma large_enough {X E : ℝ} {r : ℕ} (hx : 1 < X) (he : 100 ≤ E)
    (hlog : 100 * √X ≤ E) (hr : 0 < r) (hle : 4 * E ≤ log (r : ℝ)) :
    2 * (4096 * X ^ 3 * (exp E + 1)) ≤ r := by
  have hX : 0 < X := by linarith
  have hM : exp E + 1 ≤ 2 * exp E := by linarith [one_le_exp (by linarith : 0 ≤ E)]
  have ht : 2 * (4096 * X ^ 3 * (exp E + 1)) ≤ 2 ^ 14 * X ^ 3 * exp E := by
    refine le_trans (by gcongr : _ ≤ 2 * (4096 * X ^ 3 * (2 * exp E))) ?_
    ring_nf
    exact le_rfl
  refine ht.trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_pow, log_pow]
  norm_num
  linarith [log_sqrt_bound hX, log_le_self (by norm_num : (0 : ℝ) ≤ 2)]

lemma majority_conclusion {n m d : ℕ} {ε K C δ : ℝ}
    (hn : n ^ 2 < p) (hn' : 16 ≤ n) (hx : 1 < log (p : ℝ))
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hk : 100 ≤ K)
    (hK : 10 * (log (m : ℝ) + 1) ≤ K) (hC : 10 * K ≤ C)
    (hsm : δ ≤ 1 / 100) (he : 50 * δ ≤ ε)
    (hE : K * √(log (p : ℝ)) ≤ δ * log (n : ℝ))
    (hb : log (n : ℝ) - 5 * (K * √(log (p : ℝ))) ≤ log ((m : ℝ) ^ d))
    (hb' : log ((m : ℝ) ^ d) ≤ log (n : ℝ) - 4 * (K * √(log (p : ℝ))))
    (hD : log ((↑(2 * m - 1) : ℝ) ^ d) ≤ log (n : ℝ) + δ * log (n : ℝ)) :
    ∃ A : Finset (ZMod p), A.card = n ∧ ((A + A).card : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
      (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
      ∀ F ⊆ A, (1 + 1 / log (p : ℝ)) * n < 2 * (F.card : ℝ) →
        ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap F S ρ →
          (S.card : ℝ) ≤ exp (C * √(log (p : ℝ))) := by
  have hp := (Fact.out : p.Prime)
  let X := log (p : ℝ)
  let L := log (n : ℝ)
  let E := K * √X
  let s := δ * L
  let b := m ^ d
  let H := (2 * m - 1) ^ d
  have hsqrt : 1 ≤ √X := by
    unfold X
    nlinarith [sq_sqrt (show 0 ≤ log (p : ℝ) by linarith), sqrt_nonneg (log (p : ℝ))]
  have he' : 100 ≤ E := by unfold E; nlinarith only [hsqrt, hk]
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : 100 ≤ s := he'.trans hE
  have hs' : 100 * s ≤ L := by unfold s; nlinarith only [hsm, hL]
  have hb₀ : 0 < b := by unfold b; positivity
  have hH : 0 < H := pow_pos (by omega) _
  rw [← Nat.cast_pow] at hb hb' hD
  change L - 5 * E ≤ log (b : ℝ) at hb
  change log (b : ℝ) ≤ L - 4 * E at hb'
  have hbn : b ≤ n := by
    have : (b : ℝ) ≤ n := (log_le_log_iff (by positivity) (by positivity)).mp
      (hb'.trans (sub_le_self _ (by linarith)))
    exact_mod_cast this
  have hbp : 2 * b ≤ p := by nlinarith only [hbn, hn, hn']
  obtain ⟨r, hr, hlo, hhi⟩ := ceil_ratio (by omega : 0 < n) hb₀
  obtain ⟨hrl, hru⟩ := translates_log (by omega) hb₀ hr hlo hhi he' hb hb'
  obtain ⟨B, hz, hc, hadd, hload⟩ := dense_box hm hd
    ((Nat.pow_le_pow_left hbn 2).trans_lt hn) hbp hK hx
  change B.card = b at hc
  change E ≤ s at hE
  change log (H : ℝ) ≤ L + s at hD
  refine majority_of_box (by nlinarith only [hn, hn']) hn (by omega) hx (exp_pos E) B hz hadd
    (by rwa [hc]) (by rwa [hc]) ?_ ?_ ?_ ?_ hload ?_
  · exact mem_Icc.mpr ⟨Nat.div_pos (by omega) hb₀, Nat.div_le_self _ _⟩
  · rw [hc]
    exact budget_product hn hb₀ hr hH hs' hs (by linarith only [hb, hE])
      (by linarith only [hD, hs]) (by linarith only [hru, hE, hs])
  · exact doubling_parameter (by omega) hH hr hs
      (by unfold s L; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he hL.le)
      (by linarith only [hD, hs]) (by linarith only [hru, hE, hs])
  · rw [← log_le_iff_le_exp (by positivity), log_mul (by positivity) (by positivity), log_exp]
    have : 10 * E ≤ C * √X := by
      unfold E
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hC (sqrt_nonneg _)
    change log ((r : ℝ) + 2) + E ≤ C * √X
    linarith only [this, he', hru, log_add_two_le hr]
  · dsimp only
    rw [hc]
    have h := large_enough hx he' (mul_le_mul_of_nonneg_right hk (sqrt_nonneg X)) hr hrl
    have hX : 0 < X := by unfold X; linarith
    exact mean_lower hp.pos hb₀ hbp (by positivity)
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

end KonyGap
