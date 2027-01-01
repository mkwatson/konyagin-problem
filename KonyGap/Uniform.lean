/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyGap.Translates
import KonyObs.Progression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Counting distinct sums in every dilate -/

public section

open Finset Real
open scoped Pointwise
open KonyBohr KonyObs

namespace KonyGap

variable {p : ℕ} [Fact p.Prime]

section

variable {r : ℕ}

/-! ## Sums of two shifts -/

/-- The digit vector for the evaluation of a sum of two shifts. -/
def pairDigits (z : Fin r × Fin r) (i : Fin r) : Fin 3 :=
  ⟨(if i = z.1 then 1 else 0) + (if i = z.2 then 1 else 0), by split_ifs <;> decide⟩

lemma eval_pair (z : Fin r × Fin r) (g : Fin r → ZMod p) :
    boxMap 3 g (pairDigits z) = g z.1 + g z.2 := by
  have he : digitVector p (pairDigits z) = Pi.single z.1 1 + Pi.single z.2 1 := by
    ext i
    simp [pairDigits, digitVector, Pi.single_apply]
  simp [boxMap, he, dotProduct_add, dotProduct_single]

lemma pair_support (hp : (2 : ZMod p) ≠ 0) (z : Fin r × Fin r) (i : Fin r) :
    digitVector p (pairDigits z) i = 0 ↔ i ≠ z.1 ∧ i ≠ z.2 := by
  simp only [digitVector, pairDigits]
  split_ifs <;> simp_all [one_add_one_eq_two]

variable {k : ℕ}

/-- The rows of `v` use at most `2 * k` coordinates. Any pair using a fresh coordinate
lies outside their span, including a repeated index since two is nonzero. -/
lemma outside_span (hp : (2 : ZMod p) ≠ 0) (S : Finset (Fin r × Fin r))
    (hS : 4 * k ^ 2 < S.card) (v : Fin k → Fin r × Fin r) :
    ∃ z ∈ S, digitVector p (pairDigits z) ∉
      Submodule.span (ZMod p) (Set.range fun i => digitVector p (pairDigits (v i))) := by
  let T := (univ.image fun i => (v i).1) ∪ (univ.image fun i => (v i).2)
  have ht : T.card ≤ k + k := (card_union_le _ _).trans
    (Nat.add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have he : (T ×ˢ T).card < S.card := by
    rw [card_product]
    exact (Nat.mul_le_mul ht ht).trans_lt (by nlinarith)
  obtain ⟨z, hz, ho⟩ := exists_mem_notMem_of_card_lt_card he
  refine ⟨z, hz, ?_⟩
  intro h
  have hmem (j : Fin r) (hj : j = z.1 ∨ j = z.2) : j ∈ T := by
    by_contra hne
    let proj : (Fin r → ZMod p) →ₗ[ZMod p] ZMod p := LinearMap.proj j
    have hs : Submodule.span (ZMod p) (Set.range fun i => digitVector p (pairDigits (v i))) ≤
        LinearMap.ker proj := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (pair_support hp (v i) j).mpr
      exact ⟨fun e => hne (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, e.symm⟩)),
        fun e => hne (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, e.symm⟩))⟩
    exact (not_or.mpr ((pair_support hp z j).mp (LinearMap.mem_ker.mp (hs h)))) hj
  exact ho (mem_product.mpr ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr rfl)⟩)

lemma independent_pairs (hp : (2 : ZMod p) ≠ 0) (S : Finset (Fin r × Fin r))
    (hS : 4 * k ^ 2 < S.card) :
    ∃ v : Fin k → Fin r × Fin r, (∀ i, v i ∈ S) ∧
      LinearIndependent (ZMod p) (fun i => digitVector p (pairDigits (v i))) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  | succ k ih =>
    have h : 4 * k ^ 2 < S.card := by
      exact lt_trans (Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by decide : 2 ≠ 0)) (by decide)) hS
    obtain ⟨v, hv, hi⟩ := ih h
    obtain ⟨z, hz, ho⟩ := outside_span hp S h v
    refine ⟨Fin.cons (α := fun _ => Fin r × Fin r) z v, ?_, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [hz, hv]
    · have he : (fun i => digitVector p (pairDigits
          ((Fin.cons (α := fun _ => Fin r × Fin r) z v) i))) =
          Fin.cons (α := fun _ => Fin r → ZMod p) (digitVector p (pairDigits z))
            (fun i => digitVector p (pairDigits (v i))) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [he, linearIndependent_finCons]
      exact ⟨hi, ho⟩

/-- Independent rows give independent evaluations. Count all possible lists of rows. -/
lemma few_pair_hits (hp : (2 : ZMod p) ≠ 0) (ρ : ZMod p) (hρ : ρ ≠ 0)
    (I : Finset (ZMod p)) :
    #{g : Fin r → ZMod p | 4 * k ^ 2 < #{z : Fin r × Fin r | ρ * (g z.1 + g z.2) ∈ I}} *
      p ^ k ≤ p ^ r * (r ^ 2 * I.card) ^ k := by
  classical
  let s := univ.filter fun v : Fin k → Fin r × Fin r =>
    LinearIndependent (ZMod p) (fun i => digitVector p (pairDigits (v i)))
  let E (v : Fin k → Fin r × Fin r) := univ.filter fun g : Fin r → ZMod p =>
    ∀ i, ρ * boxMap 3 g (pairDigits (v i)) ∈ I
  have hs : s.card ≤ (r ^ 2) ^ k := by simpa [sq] using card_le_univ s
  have he : univ.filter (fun g : Fin r → ZMod p =>
      4 * k ^ 2 < #{z : Fin r × Fin r | ρ * (g z.1 + g z.2) ∈ I}) ⊆ s.biUnion E := by
    intro g hg
    obtain ⟨v, hv, hi⟩ := independent_pairs hp _ (mem_filter.mp hg).2
    refine mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hi⟩,
      mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩⟩
    rw [eval_pair]
    exact (mem_filter.mp (hv i)).2
  calc
    _ ≤ (∑ v ∈ s, (E v).card) * p ^ k :=
      Nat.mul_le_mul_right _ ((card_le_card he).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ s, p ^ r * I.card ^ k := by
      rw [sum_mul]
      exact sum_le_sum fun v hv =>
        tuple_mass (fun i => pairDigits (v i)) (mem_filter.mp hv).2 ρ hρ I
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_pow, mul_left_comm]
      gcongr

lemma card_pair_image (g : Fin r → ZMod p) (ρ : ZMod p) (I : Finset (ZMod p)) :
    let R := univ.image g
    ((R + R).image (ρ * ·) ∩ I).card ≤
      #{z : Fin r × Fin r | ρ * (g z.1 + g z.2) ∈ I} := by
  dsimp only
  refine (card_le_card ?_).trans
    (card_image_le (f := fun z : Fin r × Fin r => ρ * (g z.1 + g z.2)))
  intro y hy
  obtain ⟨hx, hi⟩ := mem_inter.mp hy
  obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx'
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

/-- Control both the shift sumset and the shifts by testing the diagonal at half the multiplier. -/
lemma small_pairs {w : ℕ} (hp : 2 < p) (hk : 1 ≤ k)
    (ht : 2 * p ^ 2 * (4 * r ^ 2 * (2 * w + 1)) ^ k ≤ p ^ k) :
    ∃ E : Finset (Fin r → ZMod p), 4 * E.card < p ^ r ∧ ∀ g ∉ E,
      let R := univ.image g
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
        ((R + R).image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card ≤ 4 * k ^ 2 ∧
        (R.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card ≤ 4 * k ^ 2 := by
  classical
  have htwo : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hp
    norm_num at h
    exact fun he => by simp [he] at h
  let s := (univ.erase (0 : ZMod p)) ×ˢ (univ : Finset (ZMod p))
  let u := 2 * w + 1
  let E (a : ZMod p × ZMod p) := univ.filter fun g : Fin r → ZMod p =>
    4 * k ^ 2 < #{z : Fin r × Fin r | a.1 * (g z.1 + g z.2) ∈ cyclicInterval a.2 u}
  have hb (a) (ha : a ∈ s) : (E a).card * p ^ k ≤ p ^ r * (r ^ 2 * u) ^ k := by
    have hi : (cyclicInterval a.2 u).card ≤ u := card_image_le.trans (card_range _).le
    exact (few_pair_hits htwo a.1 (mem_erase.mp (mem_product.mp ha).1).1
      (cyclicInterval a.2 u) (r := r) (k := k)).trans (by gcongr)
  refine ⟨s.biUnion E, ?_, ?_⟩
  · have hs : s.card ≤ p ^ 2 := by simpa [sq, ZMod.card] using card_le_univ s
    have hpow : 8 * s.card * (r ^ 2 * u) ^ k ≤ p ^ k := by
      calc
        _ ≤ 2 * p ^ 2 * 4 ^ k * (r ^ 2 * u) ^ k := by
          have : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) _
          have h := Nat.mul_le_mul hs this
          exact Nat.mul_le_mul_right _ (by linarith only [h])
        _ ≤ _ := by rw [mul_assoc, ← mul_pow, ← mul_assoc 4]; exact ht
    have he : 8 * (s.biUnion E).card ≤ p ^ r := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fact.out : p.Prime).pos k)
      calc
        _ ≤ 8 * ((∑ a ∈ s, (E a).card) * p ^ k) := by
          rw [← mul_assoc]; gcongr; exact card_biUnion_le
        _ ≤ 8 * ∑ _ ∈ s, p ^ r * (r ^ 2 * u) ^ k := by
          rw [sum_mul]; exact Nat.mul_le_mul_left _ (sum_le_sum hb)
        _ = p ^ r * (8 * s.card * (r ^ 2 * u) ^ k) := by rw [sum_const, smul_eq_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
    have := pow_pos (Fact.out : p.Prime).pos r
    omega
  · intro g hg
    let R := univ.image g
    have h (ρ : ZMod p) (hρ : ρ ≠ 0) (t : ZMod p) :
        ((R + R).image (ρ * ·) ∩ cyclicInterval t u).card ≤ 4 * k ^ 2 := by
      refine (card_pair_image g ρ _).trans (le_of_not_gt fun he => hg ?_)
      exact mem_biUnion.mpr ⟨(ρ, t), mem_product.mpr
        ⟨mem_erase.mpr ⟨hρ, mem_univ _⟩, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    dsimp only
    intro ρ hρ t
    refine ⟨h ρ hρ t, le_trans ?_ (h (ρ / 2) (div_ne_zero hρ htwo) t)⟩
    apply card_le_card
    refine inter_subset_inter ?_ (Subset.refl _)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨y + y, add_mem_add hy hy, by rw [← two_mul]; field_simp⟩

/-! ## Extending short interval estimates and changing the mean -/

lemma split_interval (t : ZMod p) {u v : ℕ} (h : u + v ≤ p) :
    cyclicInterval t (u + v) = cyclicInterval t u ∪ cyclicInterval (t + u) v ∧
      Disjoint (cyclicInterval t u) (cyclicInterval (t + u) v) := by
  constructor
  · ext x
    simp only [cyclicInterval, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hu : j < u
      · exact Or.inl ⟨j, hu, rfl⟩
      · exact Or.inr ⟨j - u, by omega, by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨u + j, by omega, by rw [Nat.cast_add, add_assoc]⟩
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, he⟩ := mem_image.mp hy
    simp only [mem_range] at hi hj
    rw [add_assoc, ← Nat.cast_add] at he
    have he' := congrArg ZMod.val (add_left_cancel he)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at he'
    omega

lemma full_interval (t : ZMod p) : cyclicInterval t p = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_image.mpr ⟨(x - t).val, mem_range.mpr (ZMod.val_lt _),
    by rw [ZMod.natCast_zmod_val]; abel⟩

/-- Remove a block of length `w` while at least `w` points would remain. -/
lemma interval_discrepancy (D : Finset (ZMod p)) {w : ℕ} (hw : 0 < w) {a θ : ℝ}
    (h : ∀ t, ∀ ℓ ∈ Icc w (min p (2 * w)),
      |((D ∩ cyclicInterval t ℓ).card : ℝ) - a * ℓ| ≤ θ * (a * ℓ))
    (t : ZMod p) (ℓ : ℕ) (hℓ : ℓ ∈ Icc w p) :
    |((D ∩ cyclicInterval t ℓ).card : ℝ) - a * ℓ| ≤ θ * (a * ℓ) := by
  induction ℓ using Nat.strong_induction_on generalizing t with
  | h ℓ ih =>
    obtain ⟨hl, hp⟩ := mem_Icc.mp hℓ
    by_cases hu : ℓ ≤ 2 * w
    · exact h t ℓ (mem_Icc.mpr ⟨hl, le_min hp hu⟩)
    have he : w + (ℓ - w) = ℓ := by omega
    obtain ⟨hi, hd⟩ := split_interval t (show w + (ℓ - w) ≤ p by omega)
    rw [he] at hi
    have hc := ih (ℓ - w) (by omega) (t + w) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hw' := h t w (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [hi, inter_union_distrib_left, card_union_of_disjoint
      (Disjoint.mono inter_subset_right inter_subset_right hd), Nat.cast_add, abs_le]
    rw [abs_le] at hc hw'
    rw [Nat.cast_sub hl] at hc
    constructor <;> linarith

lemma normalize_error {a X d x : ℝ} (hx : 1 < X) (ha : a ≤ d)
    (hd : |d - a| ≤ 2 * (1 / (8 * X)) * a)
    (he : |x - a| ≤ 2 * (1 / (8 * X)) * a) :
    |x - d| ≤ d / X := by
  have hX : 0 < X := by linarith
  have ha' := (abs_nonneg _).trans hd
  have h : 0 ≤ a := nonneg_of_mul_nonneg_right ha' (by positivity)
  rw [abs_le] at hd he ⊢
  field_simp at hd he ⊢
  constructor <;> linarith

end

/-- Evaluate the interval estimate at length `p` to replace the mixed count by the
cardinality of the entire sumset in the mean. -/
lemma counts_of_mixed {D T : Finset (ZMod p)} (hsub : T ⊆ D) {w : ℕ}
    (hw : w ∈ Icc 1 p) {a X M : ℝ} (hX : 1 < X)
    (ha : 0 ≤ a) (ht : (T.card : ℝ) = a * p)
    (hsmall : M ≤ 1 / (8 * X) * (a * w))
    (hmix : ∀ t, ∀ ℓ ∈ Icc w (min p (2 * w)),
      |((T ∩ cyclicInterval t ℓ).card : ℝ) - a * ℓ| ≤ 1 / (8 * X) * (a * ℓ))
    (hrest : ∀ t, ∀ ℓ ≤ 2 * w, ((D ∩ cyclicInterval t ℓ).card : ℝ) ≤
      (T ∩ cyclicInterval t ℓ).card + M) :
    (D.card : ℝ) ≤ 2 * T.card ∧ ∀ t, ∀ ℓ ∈ Icc w p,
      let mean := (ℓ : ℝ) * D.card / p
      |((D ∩ cyclicInterval t ℓ).card : ℝ) - mean| ≤ mean / X := by
  let θ := 1 / (8 * X)
  have hx : 0 < X := by linarith
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨hw', hwp⟩ := mem_Icc.mp hw
  have hshort (t) (ℓ) (hℓ : ℓ ∈ Icc w (min p (2 * w))) :
      |((D ∩ cyclicInterval t ℓ).card : ℝ) - a * ℓ| ≤ 2 * θ * (a * ℓ) := by
    have hu := hrest t ℓ ((mem_Icc.mp hℓ).2.trans (min_le_right _ _))
    have hl := (Nat.cast_le (α := ℝ)).mpr (card_le_card
      (inter_subset_inter hsub (Subset.refl (cyclicInterval t ℓ))))
    have hm := abs_le.mp (hmix t ℓ hℓ)
    have hs : M ≤ θ * (a * ℓ) :=
      hsmall.trans (by change θ * (a * w) ≤ _; gcongr; exact (mem_Icc.mp hℓ).1)
    change -(θ * _) ≤ _ ∧ _ ≤ θ * _ at hm
    rw [abs_le]
    constructor <;> linarith
  have hd := interval_discrepancy D hw' hshort 0 p (mem_Icc.mpr ⟨hwp, le_rfl⟩)
  rw [full_interval, inter_univ, ← ht] at hd
  constructor
  · have hθ' : 2 * θ ≤ 1 := by unfold θ; field_simp; linarith
    linarith [abs_le.mp hd, mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg (α := ℝ) T.card)]
  intro t ℓ hℓ
  have hp := (Fact.out : p.Prime).pos
  have hs : (a * ℓ : ℝ) = (ℓ : ℝ) * T.card / p := by rw [ht]; field_simp
  have hle : a * ℓ ≤ (ℓ : ℝ) * D.card / p := by
    rw [hs]
    gcongr
  refine normalize_error hX hle ?_ (interval_discrepancy D hw' hshort t ℓ hℓ)
  rw [hs, mul_comm (ℓ : ℝ), mul_comm (ℓ : ℝ), ← sub_div, ← sub_mul, abs_div, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ℓ),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans (by unfold θ; ring_nf; exact le_rfl)

lemma interval_load_mono {B P : Finset (ZMod p)} (hb : B ⊆ P) {ρ : ZMod p}
    {w ℓ : ℕ} (hl : ℓ ≤ w) (t : ZMod p) :
    (B.image (ρ * ·) ∩ cyclicInterval t ℓ).card ≤
      (P.image (ρ * ·) ∩ cyclicInterval t w).card := by
  exact card_le_card (inter_subset_inter (image_subset_image hb)
    (image_subset_image (range_mono hl)))

/-! ## The contribution of sums outside the mixed sumset -/

lemma support_extra (B R : Finset (ZMod p)) (z : ZMod p)
    {ρ : ZMod p} (hρ : ρ ≠ 0) {w : ℕ} {M : ℝ}
    (hb : ∀ t, ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (hbb : ∀ t, (((B + B).image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (hr : ∀ t, ((R.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (hrr : ∀ t, (((R + R).image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M) :
    let A := insert z (B ∪ R)
    ∀ t, (((A + A).image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤
      ((B + R).image (ρ * ·) ∩ cyclicInterval t w).card + (4 * M + 1) := by
  let A := insert z (B ∪ R)
  have hsub : A + A ⊆ B + R ∪ (B + B) ∪ (R + R) ∪ (A + {z}) := by
    intro x hx
    obtain ⟨a, ha, b, hb', rfl⟩ := mem_add.mp hx
    by_cases h : a = z
    · exact mem_union_right _ (mem_add.mpr ⟨b, hb', z, mem_singleton_self _, by rw [h, add_comm]⟩)
    by_cases h' : b = z
    · exact mem_union_right _ (add_mem_add ha (mem_singleton.mpr h'))
    apply mem_union_left
    rcases mem_union.mp ((mem_insert.mp ha).resolve_left h) with ha | ha <;>
      rcases mem_union.mp ((mem_insert.mp hb').resolve_left h') with hbr | hbr
    · exact mem_union_left _ (mem_union_right _ (add_mem_add ha hbr))
    · exact mem_union_left _ (mem_union_left _ (add_mem_add ha hbr))
    · rw [add_comm a b]
      exact mem_union_left _ (mem_union_left _ (add_mem_add hbr ha))
    · exact mem_union_right _ (add_mem_add ha hbr)
  have hA (t) : ((A.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ 2 * M + 1 := by
    have h := upper_insert (F := B ∪ R) (z := z) ρ (cyclicInterval t w)
    have hu := h.trans (Nat.add_le_add_right (card_dilate_inter_union B R _ ρ) 1)
    have h' := (Nat.cast_le (α := ℝ)).mpr hu
    push_cast at h'
    unfold A
    linarith [hb t, hr t]
  dsimp only
  intro t
  let I := cyclicInterval t w
  have hu (P Q : Finset (ZMod p)) :
      (((P ∪ Q).image (ρ * ·) ∩ I).card : ℝ) ≤ (P.image (ρ * ·) ∩ I).card +
        ((Q.image (ρ * ·) ∩ I).card : ℝ) := by exact_mod_cast card_dilate_inter_union P Q I ρ
  have h := count_translates A {z} hρ hA t
  rw [card_singleton, Nat.cast_one, one_mul] at h
  refine (Nat.cast_le.mpr (interval_load_mono hsub le_rfl t)).trans ?_
  have hb' := hbb t
  have hr' := hrr t
  linarith only [hu (B + R ∪ (B + B) ∪ (R + R)) (A + {z}), hu (B + R ∪ (B + B)) (R + R),
    hu (B + R) (B + B), h, hb', hr']

lemma large_sumset_budget {X μ M : ℝ} (hx : 1 < X) (hM : 100000 ≤ M)
    (hsize : X ^ 4 * M ^ 2 ≤ 4 * μ) :
    4 * (8 * X) * M ≤ (1 / (8 * X)) ^ 2 * μ ∧ 4 * M + 1 ≤ 1 / (8 * X) * μ := by
  have hpos : 0 < M := by linarith
  have hs : 4096 * X ^ 3 * (4 * M + 1 + 1) ≤ μ := by
    have ht : 16384 * (4 * M + 1 + 1) ≤ M ^ 2 := by nlinarith
    have hh : 16384 * X ^ 3 * (4 * M + 1 + 1) ≤ X ^ 4 * M ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ X ^ 3 by positivity),
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx.le (by decide : 3 ≤ 4)) (sq_nonneg M)]
    linarith
  obtain ⟨hu, he⟩ := variance_budget hx (by positivity) hs
  exact ⟨le_trans (by gcongr; linarith) hu, by linarith⟩

/-- Mixed sums are disjoint translates. Box sums, sums of shifts and sums with the final
point contribute a controlled error in each interval. -/
lemma uniform_of_box {n r k w H : ℕ} {M U V : ℝ} (hp : 2 < p)
    (hx : 1 < log (p : ℝ)) (hn : n ^ 2 < p) (hr : r + 1 < n)
    (hw : w ∈ Icc 1 p) (hcost : 4 * r ^ 2 * H ^ 2 ≤ (n - r - 1) * p)
    (hM : 100000 ≤ M) (hk : 1 ≤ k) (hk' : 4 * (k : ℝ) ^ 2 ≤ M)
    (hthin : 2 * p ^ 2 * (4 * r ^ 2 * (2 * w + 1)) ^ k ≤ p ^ k)
    (hU : 2 * M + 1 ≤ U) (hD : (H : ℝ) * (r + 2 : ℝ) ^ 2 ≤ V)
    (hsize : log (p : ℝ) ^ 4 * M ^ 2 ≤
      4 * ((r : ℝ) * (↑(n - r - 1) * (w : ℝ) / p)))
    (hscale : (w : ℝ) * (2 * (n * (r : ℝ))) ≤ p * log (p : ℝ) ^ 4 * U)
    (P : Finset (ZMod p)) (hP : 0 ∈ P) (hc : n ≤ P.card) (hh : ((P + P).card : ℝ) ≤ H)
    (hload : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
      (((P + P).image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M) :
    ∃ A : Finset (ZMod p), A.card = n ∧
      let D := A + A
      let X := log (p : ℝ)
      (D.card : ℝ) ≤ V ∧
      (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
      ∃ w ∈ Icc 1 p, (w : ℝ) * D.card ≤ p * X ^ 4 * U ∧
        ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p,
          ((A.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ U ∧
          ∀ ℓ ∈ Icc w p,
            let count := (D.image (ρ * ·) ∩ cyclicInterval t ℓ).card
            let mean := (ℓ : ℝ) * D.card / p
            |(count : ℝ) - mean| ≤ mean / X := by
  let X := log (p : ℝ)
  let θ := 1 / (8 * X)
  have hX : 0 < X := by unfold X; linarith
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1 := (div_le_one (by positivity : 0 < 8 * X)).mpr (by unfold X; linarith)
  have hm : 0 < M := by linarith
  have hb : n - r - 1 ≤ n := by omega
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq (hb.trans hc)
  have hne : B.Nonempty := card_pos.mp (by omega)
  have hsub : B ⊆ P + P := hB.trans (subset_add_right P hP)
  have hbb : B + B ⊆ P + P := add_subset_add hB hB
  have hI (ρ : ZMod p) (hρ : ρ ≠ 0) (t) :
      ((B.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M :=
    (Nat.cast_le.mpr (interval_load_mono hsub le_rfl t)).trans (hload ρ hρ t)
  obtain ⟨hv, he⟩ := large_sumset_budget hx hM hsize
  rw [← hcard] at hv he hcost
  obtain ⟨hrep, havoid⟩ := avoid_cost hne
    ((card_le_card hbb).trans (Nat.cast_le.mp hh)) hcost
  obtain ⟨E, hE, hpair⟩ := small_pairs hp hk hthin
  obtain ⟨g, hg, hdis, hR, hsum, hmix⟩ := exists_good_translates (mem_Icc.mp hw).1
    B hne hm ht ht' hI hv hrep havoid E hE
  let R := univ.image g
  let F := B ∪ R
  have hf : F.card = n - 1 := by
    unfold F R
    rw [card_union_of_disjoint hdis, hcard, hR]
    omega
  obtain ⟨z, hz, hu⟩ := exists_unique_double hp F
    ((Nat.pow_le_pow_left (by omega : F.card ≤ n) 2).trans_lt hn)
  let A := insert z F
  let D := A + A
  let T := B + R
  have hTD : T ⊆ D := add_subset_add (subset_union_left.trans (subset_insert z F))
    (subset_union_right.trans (subset_insert z F))
  have hRR (ρ) (hρ : ρ ≠ 0) (t) :
      (((R + R).image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M ∧
      ((R.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M := by
    obtain ⟨hs, ht⟩ := hpair g hg ρ hρ t
    exact ⟨le_trans (by exact_mod_cast hs) hk', le_trans (by exact_mod_cast ht) hk'⟩
  let a := (r : ℝ) * B.card / p
  have ha (ℓ : ℕ) : (r : ℝ) * (B.card * (ℓ : ℝ) / p) = a * ℓ := by unfold a; ring
  rw [ha] at he
  have counts (ρ : ZMod p) (hρ : ρ ≠ 0) :
      ((D.image (ρ * ·)).card : ℝ) ≤ 2 * (T.image (ρ * ·)).card ∧
      ∀ t, ∀ ℓ ∈ Icc w p, let mean := (ℓ : ℝ) * (D.image (ρ * ·)).card / p
                         |((D.image (ρ * ·) ∩ cyclicInterval t ℓ).card : ℝ) - mean| ≤ mean / X := by
    have hi := mul_right_injective₀ hρ
    have hT : ((T.image (ρ * ·)).card : ℝ) = a * p := by
      rw [card_image_of_injective _ hi, show T.card = B.card * r from hsum, Nat.cast_mul]
      unfold a
      rw [div_mul_cancel₀ _ (by positivity), mul_comm]
    refine counts_of_mixed (image_subset_image (f := (ρ * ·)) hTD) hw hx
      (show 0 ≤ a by unfold a; positivity) hT he ?_ ?_
    · intro t ℓ hℓ
      have h := hmix ρ hρ t ℓ hℓ
      dsimp only at h
      rw [ha] at h
      exact h
    · intro t ℓ hℓ
      have hl : ℓ ≤ 2 * w + 1 := by omega
      exact support_extra B R z hρ
        (fun u => (Nat.cast_le.mpr (interval_load_mono hsub hl u)).trans (hload ρ hρ u))
        (fun u => (Nat.cast_le.mpr (interval_load_mono hbb hl u)).trans (hload ρ hρ u))
        (fun u => (Nat.cast_le.mpr (interval_load_mono (Subset.refl R) hl u)).trans
          (hRR ρ hρ u).2)
        (fun u => (Nat.cast_le.mpr (interval_load_mono (Subset.refl (R + R)) hl u)).trans
          (hRR ρ hρ u).1) t
  refine ⟨A, by unfold A; rw [card_insert_of_notMem hz]; omega, ?_,
    ⟨z, mem_insert_self _ _, hu⟩, w, hw, ?_, ?_⟩
  · let Q := insert 0 (insert z R)
    have hs : A ⊆ P + Q := by
      have hleft := subset_add_left P (show 0 ∈ Q from mem_insert_self _ _)
      have hright := subset_add_right Q hP
      refine insert_subset (hright (mem_insert_of_mem (mem_insert_self _ _))) ?_
      exact union_subset (hB.trans hleft)
        ((subset_insert _ _).trans ((subset_insert _ _).trans hright))
    have hq : Q.card ≤ r + 2 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by rw [show R.card = r from hR])))
    refine (Nat.cast_le.mpr (card_sumset_of_subset hs)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    have : (Q.card : ℝ) ≤ r + (2 : ℝ) := by exact_mod_cast hq
    exact le_trans (by gcongr) hD
  · have hd := (counts 1 one_ne_zero).1
    rw [card_image_of_injective _ (mul_right_injective₀ one_ne_zero),
      card_image_of_injective _ (mul_right_injective₀ one_ne_zero),
      show T.card = B.card * r from hsum, Nat.cast_mul, hcard] at hd
    refine le_trans ?_ hscale
    exact mul_le_mul_of_nonneg_left (hd.trans (by gcongr)) (Nat.cast_nonneg _)
  · intro ρ hρ t
    have hd := (counts ρ hρ).2 t
    rw [card_image_of_injective D (mul_right_injective₀ hρ)] at hd
    refine ⟨?_, hd⟩
    let I := cyclicInterval t (2 * w + 1)
    have h := (upper_insert (F := F) (z := z) ρ I).trans
      (Nat.add_le_add_right (card_dilate_inter_union B R I ρ) 1)
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    push_cast at h'
    unfold I at h'
    exact h'.trans (by linarith only [hI ρ hρ t, (hRR ρ hρ t).2, hU])

/-! ## The scale of uniformity -/

lemma uniform_scale {p n H r : ℕ} {X M U : ℝ}
    (hX : 0 < X) (hM : 0 < M) (hU : 4 * M ^ 2 ≤ U)
    (hr : (r : ℝ) * n ≤ 2 * (H : ℝ) * (X ^ 4 * M ^ 2)) :
    (↑(p / H) : ℝ) * (2 * (n * (r : ℝ))) ≤ p * X ^ 4 * U := by
  have hw : (↑(p / H) : ℝ) * H ≤ p := by exact_mod_cast Nat.div_mul_le_self p H
  calc
    _ = (↑(p / H) : ℝ) * (2 * (r * (n : ℝ))) := by ring
    _ ≤ (↑(p / H) : ℝ) * (2 * (2 * H * (X ^ 4 * M ^ 2))) := by gcongr
    _ = (↑(p / H) : ℝ) * H * X ^ 4 * (4 * M ^ 2) := by ring
    _ ≤ _ := by gcongr

lemma uniform_mean {p n H r : ℕ} {X M : ℝ} (hp : 0 < p) (hH : 0 < H) (h : 2 * H ≤ p)
    (hb : n ≤ 2 * (n - r - 1)) (hr : H * (X ^ 4 * M ^ 2) ≤ (r : ℝ) * n) :
    X ^ 4 * M ^ 2 ≤ 4 * ((r : ℝ) * (↑(n - r - 1) * (↑(p / H) : ℝ) / p)) := by
  have hb' : (n : ℝ) ≤ 2 * ↑(n - r - 1) := by exact_mod_cast hb
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
  refine mean_lower hp hH h (by positivity) ?_
  calc
    _ = H * (X ^ 4 * M ^ 2) / 2 := by ring
    _ ≤ (r : ℝ) * n / 2 := by gcongr
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α := ℝ) r)]

lemma shift_budget {n H : ℕ} {X E s : ℝ} (hn : 0 < n) (hHp : 0 < H)
    (hx : 1 < X) (he : 100 ≤ E) (hs : E ≤ s) (hl : log X ≤ s / 10)
    (hH : log (n : ℝ) ≤ log (H : ℝ)) (hH' : log (H : ℝ) ≤ log (n : ℝ) + 2 * s + 1) :
    ∃ r : ℕ, 0 < r ∧ log (r : ℝ) ≤ 8 * s + 1 ∧
      H * (X ^ 4 * exp E ^ 2) ≤ (r : ℝ) * n ∧
      (r : ℝ) * n ≤ 2 * (H : ℝ) * (X ^ 4 * exp E ^ 2) := by
  let V := X ^ 4 * exp E ^ 2
  have hx' : 0 < X := by linarith
  have hv : 1 ≤ V := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx.le)
    (one_le_pow₀ (one_le_exp (by linarith)))
  have hle := (log_le_log_iff (by positivity) (by positivity)).mp hH
  let q := H * V / n
  have hq : 1 ≤ q := by
    rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)), one_mul]
    exact hle.trans (le_mul_of_one_le_right (by positivity) hv)
  have hr : 0 < ⌈q⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hu : (⌈q⌉₊ : ℝ) ≤ 2 * q := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ q)]
  refine ⟨⌈q⌉₊, hr, ?_, (div_le_iff₀ (by positivity : 0 < (n : ℝ))).mp (Nat.le_ceil q), ?_⟩
  · refine (log_le_log (by positivity) hu).trans ?_
    unfold q V
    rw [log_mul (by norm_num) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_exp]
    norm_num
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  · unfold q V at hu
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hu
    rw [← mul_assoc (2 : ℝ)] at hu
    exact hu

lemma pair_parameters {K C Y : ℝ} (hk : 100 ≤ K) (hy : 2 < Y)
    (hc : 3 * K ≤ C) :
    100000 ≤ exp (K * Y) ∧ 4 * (↑⌈8 * Y⌉₊ : ℝ) ^ 2 ≤ exp (K * Y) ∧
      2 * exp (K * Y) + 1 ≤ exp (C * Y) ∧ 4 * exp (K * Y) ^ 2 ≤ exp (C * Y) := by
  have hE : 200 ≤ K * Y := by nlinarith
  have hE' : 3 * (K * Y) ≤ C * Y := by nlinarith
  have hm : 100000 ≤ exp (K * Y) := by
    have h : (2 : ℝ) ^ 17 ≤ exp (K * Y) := by
      rw [← log_le_iff_le_exp (by positivity), log_pow]
      norm_num
      linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num at h
    linarith
  have hk' : (↑⌈8 * Y⌉₊ : ℝ) ≤ exp (8 * Y) :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * Y)).le.trans (add_one_le_exp _)
  have hu : 4 * exp (K * Y) ^ 2 ≤ exp (C * Y) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, log_exp]
    norm_num
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 4)]
  refine ⟨hm, ?_, le_trans (by nlinarith only [hm, sq_nonneg (exp (K * Y) - 1)]) hu, hu⟩
  refine le_trans (by gcongr : _ ≤ 4 * exp (8 * Y) ^ 2) ?_
  rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_exp]
  norm_num
  nlinarith [log_le_self (by norm_num : (0 : ℝ) ≤ 4)]

lemma box_remainder {n r : ℕ} {s : ℝ} (hn : 16 ≤ n) (hr : 0 < r)
    (hs : 100 ≤ s) (hs' : 100 * s ≤ log (n : ℝ)) (hu : log (r : ℝ) ≤ 8 * s + 1) :
    n ≤ 2 * (n - r - 1) ∧ log (n : ℝ) - 5 * s ≤ log (↑(n - r - 1) : ℝ) ∧
      3 * (↑(4 * r ^ 2 : ℕ) : ℝ) * exp (log (n : ℝ) / 2) ≤ n := by
  have hh : 12 * (r : ℝ) ^ 2 * exp (log (n : ℝ) / 2) ≤ n := by
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_exp, log_pow]
    norm_num
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 12)]
  have hsqrt : 1 ≤ exp (log (n : ℝ) / 2) := one_le_exp (by linarith)
  have hl : 12 * r ^ 2 ≤ n := by
    exact_mod_cast (le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 12 * r ^ 2) hsqrt).trans hh
  have hb : n ≤ 2 * (n - r - 1) := by
    have : 12 * r ≤ n := by nlinarith
    omega
  refine ⟨hb, ?_, ?_⟩
  · have h : log (n : ℝ) ≤ log 2 + log (↑(n - r - 1) : ℝ) := by
      have : 0 < n - r - 1 := by omega
      rw [← log_mul (by norm_num) (by positivity), log_le_log_iff (by positivity) (by positivity)]
      exact_mod_cast hb
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  · push_cast
    linarith

end KonyGap
