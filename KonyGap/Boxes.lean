/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyGap.Statement
import KonyObs.Progression
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Bounds

/-! # Intervals, thin shifts and sparse progressions -/

public section

open Finset Real
open scoped Pointwise
open KonyBohr KonyObs

namespace KonyGap

section

variable {p : ℕ} [NeZero p]

/-! ## Averaging over interval starts -/

/-- Each offset gives exactly one possible start, even for intervals that wrap around zero. -/
lemma card_starts (x : ZMod p) {w : ℕ} (hw : w ≤ p) :
    #{t : ZMod p | x ∈ cyclicInterval t w} = w := by
  have he : ({t : ZMod p | x ∈ cyclicInterval t w} : Finset _) =
      (range w).image (fun i : ℕ => x - i) := by
    ext t
    simp [cyclicInterval, eq_sub_iff_add_eq, eq_comm]
  rw [he, card_image_of_injOn, card_range]
  intro i hi j hj hij
  have h : (i : ZMod p) = j := sub_right_injective hij
  simpa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hw),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hw)] using congrArg ZMod.val h

lemma sum_inter_cyclicInterval (A : Finset (ZMod p)) {w : ℕ} (hw : w ≤ p) :
    ∑ t, (A ∩ cyclicInterval t w).card = A.card * w := by
  simp_rw [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  simp_rw [← card_filter, card_starts _ hw]
  simp

lemma exists_dense_interval (A : Finset (ZMod p)) {w : ℕ} (hw : w ≤ p) :
    ∃ t, w * A.card ≤ p * (A ∩ cyclicInterval t w).card := by
  obtain ⟨t, _, ht⟩ := exists_le_of_sum_le (univ_nonempty (α := ZMod p))
    (f := fun _ => w * A.card) (g := fun t => p * (A ∩ cyclicInterval t w).card)
    (by rw [← mul_sum _ _ p, sum_inter_cyclicInterval A hw, sum_const, card_univ,
      ZMod.card, smul_eq_mul, mul_comm w])
  exact ⟨t, ht⟩

omit [NeZero p] in
/-- Two summands use fewer than `2 * t` offsets, leaving a complementary interval. -/
lemma gap_of_subset_interval {t : ℕ} (ht : 2 * t < p) (a : ZMod p)
    {F : Finset (ZMod p)} (hF : F ⊆ cyclicInterval a t) :
    Disjoint (F + F) (cyclicInterval (a + a + ↑(2 * t)) (p - 2 * t)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (hF hu)
  obtain ⟨j, hj, rfl⟩ := mem_image.mp (hF hv)
  obtain ⟨l, hl, h⟩ := mem_image.mp hy
  simp only [mem_range] at hi hj hl
  have he : ((2 * t + l : ℕ) : ZMod p) = ↑(i + j) := by
    push_cast at h ⊢
    linear_combination h
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
  omega

/-! ## Covering intervals with few shifts -/

/-- Count draws with prescribed coordinates in `T`, clearing the denominator `p ^ k`. -/
lemma card_restricted_draws {r k : ℕ} (I : Finset (Fin r)) (hI : I.card = k)
    (T : Finset (ZMod p)) :
    p ^ k * (Fintype.piFinset (fun i : Fin r => if i ∈ I then T else univ)).card =
      T.card ^ k * p ^ r := by
  have prod_on (x : ℕ) : (∏ i : Fin r, if i ∈ I then x else 1) = x ^ k := by
    rw [prod_ite_mem univ I (fun _ => x)]
    simp [hI]
  rw [Fintype.card_piFinset, ← prod_on, ← prod_on,
    show p ^ r = ∏ _ : Fin r, p by simp, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I <;> simp [hi, ZMod.card, mul_comm]

/-- A witness to crowding is a set of `k` distinct positions in the sample. -/
lemma card_many_draws {r k : ℕ} (T : Finset (ZMod p)) :
    p ^ k * #{g : Fin r → ZMod p | k ≤ #{i | g i ∈ T}} ≤ (r * T.card) ^ k * p ^ r := by
  let S := powersetCard k (univ : Finset (Fin r))
  let D := fun I : Finset (Fin r) =>
    Fintype.piFinset (fun i => if i ∈ I then T else univ)
  have hs : ({g : Fin r → ZMod p | k ≤ #{i | g i ∈ T}} : Finset _) ⊆ S.biUnion D := by
    intro g hg
    obtain ⟨I, hsub, hI⟩ := exists_subset_card_eq (mem_filter.mp hg).2
    refine mem_biUnion.mpr ⟨I, mem_powersetCard.mpr ⟨subset_univ _, hI⟩, ?_⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    split
    · exact (mem_filter.mp (hsub ‹i ∈ I›)).2
    · exact mem_univ _
  calc
    _ ≤ p ^ k * ∑ I ∈ S, (D I).card :=
      Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ _ ∈ S, T.card ^ k * p ^ r := by
      rw [mul_sum]
      exact sum_congr rfl fun I hi => card_restricted_draws I (mem_powersetCard.mp hi).2 T
    _ ≤ _ := by
      simp only [S, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin,
        mul_pow, mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_pow r k)

lemma card_tests_lt {α Ω : Type} [Fintype Ω] [Nonempty Ω]
    (s : Finset α) {N : ℕ} (hs : s.card ≤ N) (f : α → Finset Ω)
    (hf : ∀ a ∈ s, N * (f a).card < Fintype.card Ω) :
    ∃ x, ∀ a ∈ s, x ∉ f a := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Classical.arbitrary Ω, by simp⟩
  have h : (s.biUnion f).card < (univ : Finset Ω).card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le N)
    calc
      _ ≤ N * ∑ a ∈ s, (f a).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ a ∈ s, N * (f a).card := mul_sum _ _ _
      _ < ∑ _ ∈ s, Fintype.card Ω := sum_lt_sum_of_nonempty hne hf
      _ ≤ _ := by rw [sum_const, smul_eq_mul, card_univ]; exact Nat.mul_le_mul_right _ hs
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨x, fun a ha he => hx (mem_biUnion.mpr ⟨a, ha, he⟩)⟩

omit [NeZero p] in
lemma miss_bound {r q : ℕ} (hp : 1 < p)
    (h : 4 * p * log (p : ℝ) ≤ (r : ℝ) * (p - (q : ℝ))) :
    2 * p ^ 2 * q ^ r < p ^ r := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have he : ((q : ℝ) / p) ^ r ≤ (p ^ 4 : ℝ)⁻¹ := by
    calc
      _ ≤ exp (-((p - (q : ℝ)) / p)) ^ r := by
        apply pow_le_pow_left₀ (by positivity)
        convert add_one_le_exp (-((p - (q : ℝ)) / p)) using 1
        field_simp
        ring
      _ = exp (r * -((p - (q : ℝ)) / p)) := (exp_nat_mul _ _).symm
      _ ≤ exp (-(4 * log (p : ℝ))) := by
        rw [exp_le_exp, mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ hp₀]
        linarith
      _ = _ := by rw [exp_neg, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, exp_nat_mul, exp_log hp₀]
  have ht : 2 * (p : ℝ) ^ 2 < p ^ 4 := by
    have hp₂ : 2 ≤ (p : ℝ) := by exact_mod_cast hp
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have hr : 2 * (p : ℝ) ^ 2 * q ^ r < p ^ r := by
    rw [← div_lt_one (by positivity : 0 < (p : ℝ) ^ r), mul_div_assoc, ← div_pow]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (p : ℝ) ^ 2)).trans_lt ?_
    rwa [← div_eq_mul_inv, div_lt_one (by positivity)]
  exact_mod_cast hr

/-- A bound on a nonzero count gives a lower bound on the number of successful shifts. -/
lemma count_empty {w : ℕ} (hw : w ≤ p) (A : Finset (ZMod p)) {M : ℝ}
    (hA : ∀ t, ((A ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (e : Equiv.Perm (ZMod p)) :
    (A.card : ℝ) * w ≤ (p - (#{x | A ∩ cyclicInterval (e x) w = ∅} : ℝ)) * M := by
  let f (x : ZMod p) := A ∩ cyclicInterval (e x) w
  have hsum : ∑ x, (f x).card = A.card * w := by
    rw [← sum_inter_cyclicInterval A hw]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  have hc := card_filter_add_card_filter_not (s := univ) (fun x => f x = ∅)
  rw [card_univ, ZMod.card] at hc
  have hcount : (p : ℝ) - #{x | f x = ∅} = #{x | ¬ f x = ∅} := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact_mod_cast hc.symm
  rw [← Nat.cast_mul, ← hsum, Nat.cast_sum, hcount, ← nsmul_eq_mul, ← sum_const]
  rw [sum_filter]
  refine sum_le_sum fun x _ => ?_
  split
  · exact hA (e x)
  · simp [show f x = ∅ by tauto]

lemma width_lt {r w k : ℕ} (hr : 0 < r)
    (hthin : 2 * p ^ 2 * (r * (2 * w + 1)) ^ k ≤ p ^ k) : w < p := by
  by_contra! h
  have hle : p ≤ r * (2 * w + 1) := by nlinarith
  have hp : 0 < p := NeZero.pos p
  have ht := (Nat.mul_le_mul_left (2 * p ^ 2) (Nat.pow_le_pow_left hle k)).trans hthin
  have : 2 * p ^ 2 ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa using ht) (by positivity : 0 < p ^ k)
  nlinarith

/-- Avoid both exceptional events simultaneously for each of at most `p ^ 2` tests. -/
lemma exists_draws {r k u : ℕ} {α : Type} (s : Finset α) (hs : s.card ≤ p ^ 2)
    (Q T : α → Finset (ZMod p))
    (hQ : ∀ a ∈ s, 2 * p ^ 2 * (Q a).card ^ r < p ^ r)
    (hT : ∀ a ∈ s, (T a).card ≤ u)
    (hthin : 2 * p ^ 2 * (r * u) ^ k ≤ p ^ k) :
    ∃ g : Fin r → ZMod p, ∀ a ∈ s, (∃ i, g i ∉ Q a) ∧ #{i | g i ∈ T a} < k := by
  let misses (a : α) := Fintype.piFinset (fun _ : Fin r => Q a)
  let crowded (a : α) : Finset (Fin r → ZMod p) := {g : Fin r → ZMod p | k ≤ #{i | g i ∈ T a}}
  have bound (a) (ha : a ∈ s) :
      p ^ 2 * (misses a ∪ crowded a).card < Fintype.card (Fin r → ZMod p) := by
    have hm : 2 * p ^ 2 * (misses a).card < p ^ r := by
      simpa [misses, Fintype.card_piFinset] using hQ a ha
    have hc : 2 * p ^ 2 * (crowded a).card ≤ p ^ r := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (NeZero.pos p) k)
      calc
        _ = 2 * p ^ 2 * (p ^ k * (crowded a).card) := by ring
        _ ≤ 2 * p ^ 2 * ((r * (T a).card) ^ k * p ^ r) :=
          Nat.mul_le_mul_left _ (card_many_draws (T a))
        _ ≤ 2 * p ^ 2 * ((r * u) ^ k * p ^ r) := by gcongr; exact hT a ha
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hthin
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ (card_union_le _ _)).trans_lt (by linarith)
  obtain ⟨g, hg⟩ := card_tests_lt s hs (fun a => misses a ∪ crowded a) bound
  refine ⟨g, fun a ha => ⟨?_, ?_⟩⟩
  · by_contra! he
    exact hg a ha (mem_union_left _ (Fintype.mem_piFinset.mpr he))
  · exact lt_of_not_ge fun he => hg a ha (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩))

omit [NeZero p] in
lemma card_dilated_inter_le {r : ℕ} (g : Fin r → ZMod p) (ρ : ZMod p)
    (I : Finset (ZMod p)) :
    ((univ.image g).image (ρ * ·) ∩ I).card ≤ #{i | ρ * g i ∈ I} := by
  refine (card_le_card ?_).trans (card_image_le (f := fun i => ρ * g i))
  intro x hx
  obtain ⟨hu, hi⟩ := mem_inter.mp hx
  obtain ⟨u, hug, rfl⟩ := mem_image.mp hu
  obtain ⟨i, _, rfl⟩ := mem_image.mp hug
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

lemma miss_shifts {r w : ℕ} (B : Finset (ZMod p)) {M : ℝ} (hM : 0 < M)
    (hw : w ≤ p) (hp : 1 < p)
    (hcover : 4 * p * log (p : ℝ) * M ≤ (r : ℝ) * B.card * w)
    {ρ : ZMod p} (hinj : Function.Injective (ρ * ·))
    (hB : ∀ t, ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (e : Equiv.Perm (ZMod p)) :
    2 * p ^ 2 * #{x | B.image (ρ * ·) ∩ cyclicInterval (e x) w = ∅} ^ r < p ^ r := by
  have h := count_empty hw _ hB e
  rw [card_image_of_injective _ hinj] at h
  apply miss_bound hp
  apply le_of_mul_le_mul_right _ hM
  refine hcover.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ## Anchoring and the effect of deletion -/

omit [NeZero p] in
lemma mem_of_short {w : ℕ} {x y : ZMod p} (h : Short w (x - y)) :
    x ∈ cyclicInterval (y - (w : ZMod p)) (2 * w + 1) := by
  obtain ⟨a, ha, h⟩ := h
  rw [abs_le] at h
  refine mem_image.mpr ⟨(a + w).toNat, mem_range.mpr (by omega), ?_⟩
  have he : (((a + w).toNat : ℕ) : ZMod p) = a + (w : ZMod p) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add, Int.cast_natCast]
  rw [he, ha]
  abel

omit [NeZero p] in
/-- Once every interval of length `w` meets the sumset, a single point of `S` locates
all of its dilated points in an interval of length `2 * w + 1`. -/
lemma card_le_of_fitsGap {A F S : Finset (ZMod p)} {ρ : ZMod p}
    (hinj : Function.Injective (ρ * ·)) {w : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hload : ∀ t, ((A.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ U)
    (hhit : ∀ t, ((F + F).image (ρ * ·) ∩ cyclicInterval t w).Nonempty)
    (hS : S ⊆ A) (hgap : FitsGap F S ρ) : (S.card : ℝ) ≤ U := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simpa using hU
  obtain ⟨t, h, hd, hs⟩ := hgap
  have hw : h ≤ w := by
    by_contra! hlt
    obtain ⟨x, hx⟩ := hhit t
    obtain ⟨hx, hi⟩ := mem_inter.mp hx
    exact disjoint_left.mp hd hx (image_subset_image (range_mono hlt.le) hi)
  have hsub : S.image (ρ * ·) ⊆ A.image (ρ * ·) ∩
      cyclicInterval (ρ * y - (w : ZMod p)) (2 * w + 1) := by
    intro x hx
    refine mem_inter.mpr ⟨image_subset_image hS hx, ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    apply mem_of_short
    rw [← mul_sub]
    exact (hs u hu y hy).mono hw
  rw [← card_image_of_injective S hinj]
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hload _)

omit [NeZero p] in
lemma log_gt_one {n : ℕ} (hp : p.Prime) (hn : n ^ 2 < p)
    {C : ℝ} (hC : 1 ≤ C) (hl : C * √(log (p : ℝ)) ≤ log (n : ℝ)) :
    1 < log (p : ℝ) := by
  have hX : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
  have hs : √(log (p : ℝ)) ≤ log (n : ℝ) :=
    (le_mul_of_one_le_left (sqrt_nonneg _) hC).trans hl
  have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by
    simp only [he, Nat.cast_zero, log_zero] at hs
    exact (sqrt_pos_of_pos hX).not_ge hs
  have hx := log_lt_log (by positivity : 0 < (n : ℝ) ^ 2) (by exact_mod_cast hn : (n : ℝ) ^ 2 < p)
  rw [log_pow] at hx
  norm_num at hx
  nlinarith [sq_sqrt hX.le, sqrt_nonneg (log (p : ℝ))]

omit [NeZero p] in
lemma inter_card_as_filter (A : Finset (ZMod p)) {ρ : ZMod p}
    (hinj : Function.Injective (ρ * ·)) (t x : ZMod p) (w : ℕ) :
    #{y ∈ A | ρ * (x + y) ∈ cyclicInterval t w} =
      (A.image (ρ * ·) ∩ cyclicInterval (t - ρ * x) w).card := by
  rw [← filter_mem_eq_inter, filter_image, card_image_of_injective _ hinj]
  congr 1
  refine filter_congr fun y _ => ?_
  simp only [cyclicInterval, mem_image, mul_add]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  constructor <;> intro he <;> linear_combination he

omit [NeZero p] in
/-- If a sum misses the interval for every pair in `F`, each edge from `F` ends in
its complement. The lower and upper degree bounds then contradict `hsize`. -/
lemma majority_hit {A F : Finset (ZMod p)} (hF : F ⊆ A)
    {ρ : ZMod p} (hinj : Function.Injective (ρ * ·))
    {w : ℕ} {l u : ℝ} (hcount : ∀ t,
      ((A.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ∈ Set.Icc l u)
    (hsize : ((A.card : ℝ) - F.card) * u < F.card * l) (t : ZMod p) :
    ((F + F).image (ρ * ·) ∩ cyclicInterval t w).Nonempty := by
  by_contra h
  let P (x y : ZMod p) := ρ * (x + y) ∈ cyclicInterval t w
  have hlo (x) (hx : x ∈ F) : l ≤ (#{y ∈ A \ F | P x y} : ℝ) := by
    have he : (A \ F).filter (P x) = A.filter (P x) := by
      ext y
      simp only [mem_filter, mem_sdiff]
      refine ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, ?_⟩, hy.2⟩⟩
      exact fun hf => h ⟨_, mem_inter.mpr ⟨mem_image_of_mem _
        (mem_add.mpr ⟨x, hx, y, hf, rfl⟩), hy.2⟩⟩
    rw [he, inter_card_as_filter A hinj]
    exact (hcount _).1
  have hup (y) : (#{x ∈ F | P x y} : ℝ) ≤ u := by
    have hsub : F.filter (fun x => P x y) ⊆ A.filter (P y) := by
      intro x hx
      obtain ⟨hx, he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hF hx, by simpa [P, add_comm y] using he⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [inter_card_as_filter A hinj]
    exact (hcount _).2
  apply hsize.not_ge
  calc
    _ = ∑ _ ∈ F, l := by simp
    _ ≤ ∑ x ∈ F, (#{y ∈ A \ F | P x y} : ℝ) := sum_le_sum hlo
    _ = ∑ y ∈ A \ F, (#{x ∈ F | P x y} : ℝ) := by
      simp_rw [card_filter, Nat.cast_sum]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ A \ F, u := sum_le_sum fun y _ => hup y
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hF,
        Nat.cast_sub (card_le_card hF)]

end

section
variable {p : ℕ} [Fact p.Prime]

/-! ## Choosing a progression and filling to the prescribed size -/

/-- Discarding the first coordinates of all collisions makes the restriction injective. -/
lemma card_image_add_collisions {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    S.card ≤ (S.image f).card + #{xy ∈ S ×ˢ S | xy.1 ≠ xy.2 ∧ f xy.1 = f xy.2} := by
  let C := (S ×ˢ S).filter fun xy => xy.1 ≠ xy.2 ∧ f xy.1 = f xy.2
  have hs : C.image Prod.fst ⊆ S := by
    intro x hx
    obtain ⟨xy, he, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp he).1).1
  have hi : (S \ C.image Prod.fst).card ≤ (S.image f).card := by
    refine card_le_card_of_injOn f (fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1) ?_
    intro x hx y hy h
    by_contra hne
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x, y), mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩, hne, h⟩, rfl⟩)
  rw [← card_sdiff_add_card_eq_card hs]
  exact Nat.add_le_add hi card_image_le

/-- It suffices to count collisions on a fixed sample of `2 * n` digit vectors. -/
lemma card_small_boxes {m d n : ℕ} (hmp : m ≤ p) (hn : 2 * n ≤ m ^ d)
    (hnp : n ^ 2 < p) (hn' : 16 ≤ n) :
    4 * #{g : Fin d → ZMod p | (univ.image (boxMap m g)).card < n} ≤ p ^ d := by
  obtain ⟨S, _, hS⟩ := exists_subset_card_eq
    (show 2 * n ≤ (univ : Finset (Fin d → Fin m)).card by simpa using hn)
  let s := univ.filter fun g : Fin d → ZMod p => (univ.image (boxMap m g)).card < n
  let P (g : Fin d → ZMod p) (z : (Fin d → Fin m) × (Fin d → Fin m)) :=
    z.1 ≠ z.2 ∧ boxMap m g z.1 = boxMap m g z.2
  have hl (g) (hg : g ∈ s) : (n : ℝ) ≤ 1 * #{z ∈ S ×ˢ S | P g z} := by
    have hlt := (card_le_card (image_subset_image (f := boxMap m g) (subset_univ S))).trans_lt
      (mem_filter.mp hg).2
    have he : S.card ≤ (S.image (boxMap m g)).card + #{z ∈ S ×ˢ S | P g z} :=
      card_image_add_collisions S _
    rw [one_mul, Nat.cast_le]
    omega
  have hu (z) (_ : z ∈ S ×ˢ S) : #{g | P g z} * p ≤ p ^ d := by
    by_cases h : z.1 = z.2
    · simp [P, h]
    · simpa [P, h] using collision_mass hmp z.1 z.2 h
  have h := card_many s _ P (by norm_num) hl hu
  rw [one_mul, card_product, hS] at h
  have hnat : s.card * n * p ≤ 2 * n * (2 * n) * p ^ d := by exact_mod_cast h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n * p by positivity)
  calc
    _ = 4 * (s.card * n * p) := by ring
    _ ≤ 4 * (2 * n * (2 * n) * p ^ d) := Nat.mul_le_mul_left _ hnat
    _ = p ^ d * (16 * n ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn' hnp.le)

/-- Avoid both loss of too many original points and excess load in the doubled box. -/
lemma exists_box {m d n H : ℕ} {E : ℝ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hn : 2 * n ≤ m ^ d) (hnp : n ^ 2 < p) (hn' : 16 ≤ n)
    (hN : (2 * m - 1) ^ d ≤ H) (hH : 2 * H ≤ p)
    (hz : ∃ z, 2 * log (↑(2 * m - 1) : ℝ) < z ∧
      z + 3 * log (↑(2 * m - 1) : ℝ) ≤ E ∧
      2 * log p * log (↑(2 * m - 1) : ℝ) ≤
        z * (z + log ((H : ℝ) / (↑(2 * m - 1) : ℝ) ^ d))) :
    ∃ P : Finset (ZMod p), 0 ∈ P ∧ n ≤ P.card ∧ (P + P).card ≤ (2 * m - 1) ^ d ∧
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
        (((P + P).image (ρ * ·) ∩ cyclicInterval t (2 * (p / H) + 1)).card : ℝ) ≤ exp E := by
  let D := 2 * m - 1
  have hDp : D ≤ p := (Nat.le_self_pow (by omega : d ≠ 0) D).trans (hN.trans (by omega))
  have hmp : m ≤ p := by unfold D at hDp; omega
  let small := univ.filter fun g : Fin d → ZMod p => (univ.image (boxMap m g)).card < n
  have hs : 4 * small.card ≤ p ^ d := card_small_boxes hmp hn hnp hn'
  have ho := card_overloaded (show 2 ≤ D by unfold D; omega) hDp hN hH hz
  have hu : (small ∪ overloaded D d p H E).card < (univ : Finset (Fin d → ZMod p)).card := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hp := pow_pos (Fact.out : p.Prime).pos d
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hu
  rw [notMem_union] at hg
  have hm₀ : NeZero m := ⟨by omega⟩
  refine ⟨univ.image (boxMap m g), mem_image.mpr ⟨0, mem_univ _, ?_⟩,
    le_of_not_gt (fun h => hg.1 (mem_filter.mpr ⟨mem_univ _, h⟩)), ?_⟩
  · simp [boxMap, digitVector, dotProduct]
  · rw [box_sumset hm]
    exact ⟨card_image_le.trans (by simp),
      fun _ hρ t => load_of_not_overloaded hg.2 hρ t le_rfl⟩

/-- Choose a point whose double lies outside the old sumset. -/
lemma exists_unique_double (hp : 2 < p) (F : Finset (ZMod p)) (hF : F.card ^ 2 < p) :
    ∃ z ∉ F, #{xy ∈ insert z F ×ˢ insert z F | xy.1 + xy.2 = z + z} = 1 := by
  have ht : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt hp
    norm_num at h
    exact fun he => by simp [he] at h
  have hc : (F + F).card < (univ.image (fun z : ZMod p => 2 * z)).card := by
    rw [card_image_of_injective _ (mul_right_injective₀ ht), card_univ, ZMod.card]
    exact card_add_le.trans_lt (by rwa [← sq])
  obtain ⟨x, hx, h⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨z, _, rfl⟩ := mem_image.mp hx
  rw [two_mul] at h
  refine ⟨z, fun hz => h (add_mem_add hz hz), ?_⟩
  rw [card_eq_one]
  refine ⟨(z, z), ?_⟩
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl | ha, hb⟩, he⟩
    · exact ⟨rfl, add_left_cancel he⟩
    rcases hb with rfl | hb
    · exact ⟨add_right_cancel he, rfl⟩
    · exact False.elim (h (mem_add.mpr ⟨a, ha, b, hb, he⟩))
  · rintro ⟨rfl, rfl⟩
    simp

lemma card_sumset_of_subset {A P T : Finset (ZMod p)} (h : A ⊆ P + T) :
    (A + A).card ≤ (P + P).card * T.card ^ 2 := by
  have hs := add_subset_add h h
  rw [add_add_add_comm] at hs
  rw [sq]
  exact (card_le_card hs).trans (card_add_le.trans (Nat.mul_le_mul_left _ card_add_le))

lemma card_dilate_inter_union (A B I : Finset (ZMod p)) (ρ : ZMod p) :
    ((A ∪ B).image (ρ * ·) ∩ I).card ≤
      (A.image (ρ * ·) ∩ I).card + (B.image (ρ * ·) ∩ I).card := by
  rw [image_union, union_inter_distrib_right]
  exact card_union_le _ _

/-- Extend the chosen box subset and shifts inside their common container, reserving
one place for a point with a uniquely represented double. -/
lemma fill_box {n r : ℕ} (hn : n ^ 2 < p) (hp : 2 < p)
    {P B R : Finset (ZMod p)} (hP : 0 ∈ P) (hc : n ≤ P.card)
    (hb : B ⊆ P) (hsize : B.card + r < n) (hr : R.card ≤ r) :
    ∃ A : Finset (ZMod p), A.card = n ∧
      (A + A).card ≤ (P + P).card * (r + 2) ^ 2 ∧
      (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
      B + R ⊆ A + A ∧ ∀ (ρ : ZMod p) (I : Finset (ZMod p)),
        (A.image (ρ * ·) ∩ I).card ≤
          (P.image (ρ * ·) ∩ I).card + (R.image (ρ * ·) ∩ I).card + 1 := by
  have hs : (B ∪ R).card ≤ n - 1 := (card_union_le _ _).trans (by omega)
  obtain ⟨F, hlo, hhi, hf⟩ := exists_subsuperset_card_eq
    (union_subset_union hb (Subset.refl R)) hs
    ((Nat.sub_le n 1).trans (hc.trans (card_le_card (subset_union_left (s₂ := R)))))
  obtain ⟨z, hz, hu⟩ := exists_unique_double hp F
    ((Nat.pow_le_pow_left (show F.card ≤ n by omega) 2).trans_lt hn)
  have hA : insert z F ⊆ P ∪ R ∪ {z} := by
    rw [union_singleton]
    exact insert_subset_insert _ hhi
  refine ⟨insert z F, by rw [card_insert_of_notMem hz]; omega, ?_,
    ⟨z, mem_insert_self _ _, hu⟩, ?_, ?_⟩
  · let T := insert 0 (insert z R)
    have hT : T.card ≤ r + 2 := (card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ hr)))
    have hsub : insert z F ⊆ P + T := by
      apply hA.trans
      have hleft := subset_add_left P (show 0 ∈ T from mem_insert_self _ _)
      have hright := subset_add_right T hP
      exact union_subset (union_subset hleft
        ((subset_insert _ _).trans ((subset_insert _ _).trans hright)))
        (singleton_subset_iff.mpr (hright (mem_insert_of_mem (mem_insert_self _ _))))
    exact (card_sumset_of_subset hsub).trans (by gcongr)
  · have hsub := hlo.trans (subset_insert z F)
    exact add_subset_add (subset_union_left.trans hsub) (subset_union_right.trans hsub)
  · intro ρ I
    have hz' : (({z} : Finset _).image (ρ * ·) ∩ I).card ≤ 1 :=
      (card_le_card inter_subset_left).trans (by simp)
    exact (card_le_card (inter_subset_inter (image_subset_image hA) (Subset.refl I))).trans
      ((card_dilate_inter_union _ _ I ρ).trans
        (Nat.add_le_add (card_dilate_inter_union _ _ I ρ) hz'))

end

/-! ## Parameters for the largest gap -/

lemma log_ceil_exp {x : ℝ} (hx : 0 ≤ x) :
    x ≤ log (⌈exp x⌉₊ : ℝ) ∧ log (⌈exp x⌉₊ : ℝ) ≤ x + 1 := by
  have hp := Nat.ceil_pos.mpr (exp_pos x)
  rw [le_log_iff_exp_le (by positivity), log_le_iff_le_exp (by positivity), exp_add]
  refine ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (exp_pos x).le).le.trans ?_⟩
  nlinarith [one_le_exp hx, exp_one_gt_d9]

lemma log_add_two_le {r : ℕ} (hr : 0 < r) :
    log ((r : ℝ) + 2) ≤ log (r : ℝ) + 2 := by
  rw [log_le_iff_le_exp (by positivity), exp_add, exp_log (by positivity)]
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [add_one_le_exp 2]

lemma log_sqrt_bound {x : ℝ} (hx : 0 < x) : log x ≤ 2 * √x := by
  rw [← sq_sqrt hx.le, log_pow, sqrt_sq (sqrt_nonneg _)]
  norm_num
  linarith [log_le_self (sqrt_nonneg x)]

lemma log_range {p n : ℕ} (hp : p.Prime) (hn : n ^ 2 < p)
    {C : ℝ} (hC : 1 ≤ C) (hl : C * √(log (p : ℝ)) ≤ log (n : ℝ)) :
    0 < n ∧ 1 < log (p : ℝ) ∧ 2 * log (n : ℝ) < log (p : ℝ) ∧
      2 < log (p : ℝ) / log (n : ℝ) ∧ log (p : ℝ) / log (n : ℝ) ≤ √(log (p : ℝ)) := by
  have hX := log_gt_one hp hn hC hl
  have hs : √(log (p : ℝ)) ≤ log (n : ℝ) :=
    (le_mul_of_one_le_left (sqrt_nonneg _) hC).trans hl
  have hL := (sqrt_pos_of_pos (show 0 < log (p : ℝ) by linarith)).trans_le hs
  have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by simp [he] at hL
  have hx := log_lt_log (by positivity : 0 < (n : ℝ) ^ 2) (by exact_mod_cast hn : (n : ℝ) ^ 2 < p)
  rw [log_pow] at hx
  norm_num at hx
  refine ⟨hn', hX, hx, (lt_div_iff₀ hL).mpr hx, (div_le_iff₀ hL).mpr ?_⟩
  nlinarith [sq_sqrt (show 0 ≤ log (p : ℝ) by linarith), sqrt_nonneg (log (p : ℝ))]

lemma width_estimates {p H : ℕ} (hH : 0 < H) (h : 2 * H ≤ p) :
    (p : ℝ) ≤ 2 * H * ↑(p / H) ∧ ((2 * (p / H) + 1 : ℕ) : ℝ) * H ≤ 3 * p := by
  have hdiv := Nat.div_mul_le_self p H
  have hlt := Nat.lt_mul_div_succ p hH
  constructor
  · exact_mod_cast (show p ≤ 2 * H * (p / H) by nlinarith)
  · exact_mod_cast (show (2 * (p / H) + 1) * H ≤ 3 * p by nlinarith)

lemma thin_parameters {p H r k : ℕ} (hp : 2 ≤ p) (hH : 0 < H) (h : 2 * H ≤ p)
    {L : ℝ} (hsize : 3 * r * exp (L / 2) ≤ H)
    (hk : 6 * log (p : ℝ) ≤ (k : ℝ) * L) :
    2 * p ^ 2 * (r * (2 * (p / H) + 1)) ^ k ≤ p ^ k := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  let u := 2 * (p / H) + 1
  have hu : (u : ℝ) * H ≤ 3 * p := (width_estimates hH h).2
  have hs : (r : ℝ) * u * exp (L / 2) ≤ p := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < H by positivity)
    calc
      _ = (r : ℝ) * exp (L / 2) * (u * (H : ℝ)) := by ring
      _ ≤ (r : ℝ) * exp (L / 2) * (3 * p) := by gcongr
      _ = p * (3 * r * exp (L / 2)) := by ring
      _ ≤ _ := by gcongr
  have he : 2 * (p : ℝ) ^ 2 ≤ exp (L / 2) ^ k := by
    rw [← exp_nat_mul]
    calc
      _ ≤ (p : ℝ) ^ 3 := by nlinarith [mul_le_mul_of_nonneg_right hp' (sq_nonneg (p : ℝ))]
      _ = exp (3 * log (p : ℝ)) := by rw [show (3 : ℝ) = ↑(3 : ℕ) by norm_num,
          exp_nat_mul, exp_log hp₀]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hb := pow_le_pow_left₀ (by positivity) hs k
  rw [mul_pow, mul_comm] at hb
  exact_mod_cast (mul_le_mul_of_nonneg_right he
    (show 0 ≤ ((r : ℝ) * u) ^ k by positivity)).trans hb

lemma cover_parameters {p n H r : ℕ} (hn : 2 ≤ n) (hH : 0 < H) (h : 2 * H ≤ p)
    {M : ℝ} (hM : 0 < M) (hsize : 24 * log (p : ℝ) * M * H ≤ (r : ℝ) * n) :
    4 * p * log (p : ℝ) * M ≤ (r : ℝ) * ↑(n / 2) * ↑(p / H) := by
  have hX : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have hn' : (n : ℝ) ≤ 3 * ↑(n / 2) := by exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3 * H by positivity)
  calc
    _ ≤ 3 * H * (4 * (2 * H * (↑(p / H) : ℝ)) * log (p : ℝ) * M) := by
      gcongr
      exact (width_estimates hH h).1
    _ = (24 * log (p : ℝ) * M * H) * (H * (↑(p / H) : ℝ)) := by ring
    _ ≤ ((r : ℝ) * n) * (H * (↑(p / H) : ℝ)) := by gcongr
    _ ≤ ((r : ℝ) * (3 * ↑(n / 2))) * (H * (↑(p / H) : ℝ)) := by gcongr
    _ = _ := by ring

lemma doubled_log {m : ℕ} (hm : 2 ≤ m) :
    log (↑(2 * m - 1) : ℝ) ≤ log (m : ℝ) + 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) := by linarith
  rw [log_le_iff_le_exp (by exact_mod_cast (show 0 < 2 * m - 1 by omega)),
    exp_add, exp_log hpos]
  have : (↑(2 * m - 1) : ℝ) ≤ 2 * m := by exact_mod_cast Nat.sub_le (2 * m) 1
  nlinarith [exp_one_gt_d9]

lemma log_box {m d : ℕ} {L δ : ℝ} (hm : 2 ≤ m) (ha : 2 ≤ log (m : ℝ) * δ)
    (hδ : 0 < δ) (hL : 10 * log (m : ℝ) ≤ δ * L) (hsmall : δ ≤ 1 / 100)
    (hd' : d * log (m : ℝ) ≤ L + 1 + log (m : ℝ)) :
    log ((↑(2 * m - 1) : ℝ) ^ d) ≤ L + δ * L := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) := by linarith
  have hlog : 1 ≤ log (m : ℝ) := by nlinarith [log_pos (show (1 : ℝ) < m by linarith)]
  have hx := doubled_log hm
  have hl : 0 < L := by by_contra! he; nlinarith
  have hd'' : (d : ℝ) ≤ δ * L * (3 / 4) := by
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left hd' hδ.le, mul_le_mul_of_nonneg_right hsmall hl.le,
      mul_le_mul_of_nonneg_left hsmall (show 0 ≤ log (m : ℝ) by linarith)]
  rw [log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) d)]

lemma exists_digits {n m : ℕ} {δ : ℝ} (hn : 0 < n) (hm : 2 ≤ m)
    (ha : 2 ≤ log (m : ℝ) * δ) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 100)
    (hL : 10 * log (m : ℝ) ≤ δ * log (n : ℝ)) (hl : 0 < log (n : ℝ)) :
    ∃ d : ℕ, 1 ≤ d ∧ 2 * n ≤ m ^ d ∧
      log ((↑(2 * m - 1) : ℝ) ^ d) ≤ log (n : ℝ) + δ * log (n : ℝ) := by
  have ham : 0 < log (m : ℝ) := log_pos (by exact_mod_cast hm)
  let x := (log (n : ℝ) + 1) / log (m : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have hd := (div_le_iff₀ ham).mp (Nat.le_ceil x)
  have hd' := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx.le).le ham.le
  dsimp [x] at hd'
  rw [add_mul, div_mul_cancel₀ _ ham.ne', one_mul] at hd'
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr hx, ?_, log_box hm ha hδ hL hsmall hd'⟩
  have ht : (2 : ℝ) * n ≤ (m : ℝ) ^ ⌈x⌉₊ := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num)
      (by positivity), log_pow]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast ht

lemma overload_parameters {X L δ K a b : ℝ} (hl : 0 < L) (hX : 2 * L < X)
    (ha : 0 < a) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 100) (hK : 10 * a ≤ K * δ)
    (hb : δ * L ≤ b) :
    ∃ z, 2 * a < z ∧ z + 3 * a ≤ K * (X / L) ∧ 2 * X * a ≤ z * (z + b) := by
  have hk : 0 < K := by by_contra! he; nlinarith
  have hy := (lt_div_iff₀ hl).mpr hX
  have hka : 10 * a ≤ K := by nlinarith
  have hE : 10 * a < K * (X / L) := by nlinarith
  let z := K * (X / L) / 2
  have hz : 0 < z := by unfold z; linarith
  refine ⟨z, by unfold z; linarith, by unfold z; linarith, ?_⟩
  calc
    _ ≤ K * δ * X / 2 := by nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : 0 ≤ X)]
    _ = z * (δ * L) := by unfold z; field_simp
    _ ≤ _ := by gcongr; linarith

/-- The extra factor in `H` relative to the doubled box pays for the rank estimate. -/
lemma exists_sparse_box {p : ℕ} [Fact p.Prime] {n m H : ℕ} {δ K : ℝ} (hn : n ^ 2 < p) (hn' : 16 ≤ n)
    (hm : 2 ≤ m) (ha : 2 ≤ log (m : ℝ) * δ) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 100)
    (hK : 10 * (log (m : ℝ) + 1) ≤ K * δ)
    (hL : 10 * log (m : ℝ) ≤ δ * log (n : ℝ))
    (hH : log (n : ℝ) + 2 * δ * log (n : ℝ) ≤ log (H : ℝ)) (hHp : 2 * H ≤ p) (hH' : 0 < H) :
    ∃ P : Finset (ZMod p), 0 ∈ P ∧ n ≤ P.card ∧ ((P + P).card : ℝ) ≤ H ∧
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
        (((P + P).image (ρ * ·) ∩ cyclicInterval t (2 * (p / H) + 1)).card : ℝ) ≤
          exp (K * (log (p : ℝ) / log (n : ℝ))) := by
  have hL' : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hx := log_lt_log (by positivity : 0 < (n : ℝ) ^ 2) (by exact_mod_cast hn : (n : ℝ) ^ 2 < p)
  rw [log_pow] at hx
  norm_num at hx
  obtain ⟨d, hd, hnd, hN⟩ := exists_digits (by omega) hm ha hδ hsmall hL hL'
  let D := 2 * m - 1
  have hD : 1 < D := by unfold D; omega
  have ha' : 0 < log (D : ℝ) := log_pos (by exact_mod_cast hD)
  have hNH : D ^ d ≤ H := by
    have : (D : ℝ) ^ d ≤ H := (log_le_log_iff (by positivity) (by positivity)).mp
      (hN.trans (by nlinarith))
    exact_mod_cast this
  have hz := overload_parameters hL' hx ha' hδ hsmall
    (le_trans (mul_le_mul_of_nonneg_left (doubled_log hm) (by norm_num : (0 : ℝ) ≤ 10)) hK)
    (b := log ((H : ℝ) / (D : ℝ) ^ d)) (by
      rw [log_div (by positivity) (by positivity)]
      unfold D
      linarith)
  obtain ⟨P, hP, hc, hcard, hi⟩ := exists_box hm hd hnd hn hn' hNH hHp hz
  exact ⟨P, hP, hc, by exact_mod_cast hcard.trans hNH, hi⟩

lemma exists_positive_scale {ε : ℝ} (he : 0 < ε) :
    ∃ (δ : ℝ) (m : ℕ) (K C : ℝ), 0 < δ ∧ δ ≤ 1 / 100 ∧ 50 * δ ≤ ε ∧
      2 ≤ m ∧ 2 ≤ log (m : ℝ) * δ ∧ 10 * (log (m : ℝ) + 1) ≤ K * δ ∧
      100 ≤ K ∧ K + 2 ≤ C ∧ K ≤ δ * C := by
  let δ := min (1 / 100) (ε / 50)
  have hδ : 0 < δ := by unfold δ; positivity
  let m := ⌈exp (2 / δ)⌉₊
  have hm : 2 ≤ m := by
    have h : 1 < (m : ℝ) := (one_lt_exp_iff.mpr (by positivity : 0 < 2 / δ)).trans_le
      (Nat.le_ceil _)
    exact_mod_cast h
  let K := max 100 (10 * (log (m : ℝ) + 1) / δ)
  refine ⟨δ, m, K, max (K + 2) (K / δ), hδ, min_le_left _ _, ?_, hm,
    (div_le_iff₀ hδ).mp (log_ceil_exp (by positivity : 0 ≤ 2 / δ)).1,
    (div_le_iff₀ hδ).mp (le_max_right _ _), le_max_left _ _, le_max_left _ _, ?_⟩
  · linarith [show δ ≤ ε / 50 from min_le_right _ _]
  · rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (le_max_right _ _)

lemma scales_of_range {p n : ℕ} {C K δ : ℝ}
    (hp : p.Prime) (hn : n ^ 2 < p) (hK : 100 ≤ K) (hC : K + 2 ≤ C)
    (hδ : 0 < δ) (hsmall : δ ≤ 1 / 100) (hKC : K ≤ δ * C)
    (hl : C * √(log (p : ℝ)) ≤ log (n : ℝ)) :
    16 ≤ n ∧ 1 < log (p : ℝ) ∧ 2 * log (n : ℝ) < log (p : ℝ) ∧
      2 < log (p : ℝ) / log (n : ℝ) ∧ K ≤ δ * log (n : ℝ) ∧
      K * (log (p : ℝ) / log (n : ℝ)) ≤ δ * log (n : ℝ) ∧
      log (log (p : ℝ)) ≤ δ * log (n : ℝ) := by
  obtain ⟨hn', hx, hxL, hy, hy'⟩ := log_range hp hn (by linarith : 1 ≤ C) hl
  have hs : 1 ≤ √(log (p : ℝ)) := by
    nlinarith [sq_sqrt (show 0 ≤ log (p : ℝ) by linarith), sqrt_nonneg (log (p : ℝ))]
  have hb : K * √(log (p : ℝ)) ≤ δ * log (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hKC (sqrt_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hδ.le)
  have hk : K ≤ δ * log (n : ℝ) := by nlinarith
  have hl' : 0 < log (n : ℝ) := by by_contra! he; nlinarith
  refine ⟨?_, hx, hxL, hy, hk, (mul_le_mul_of_nonneg_left hy' (by linarith : 0 ≤ K)).trans hb,
    (log_sqrt_bound (by linarith : 0 < log (p : ℝ))).trans (by nlinarith)⟩
  have hle : (16 : ℝ) ≤ n := by
    rw [← log_le_log_iff (by norm_num) (by positivity)]
    nlinarith [log_le_self (by norm_num : (0 : ℝ) ≤ 16)]
  exact_mod_cast hle

lemma rounding_bounds {p n H r : ℕ} {s : ℝ} (hn : 16 ≤ n)
    (hx : 2 * log (n : ℝ) < log (p : ℝ)) (hs : 100 ≤ s) (hs' : 100 * s ≤ log (n : ℝ))
    (hH : log (H : ℝ) ≤ log (n : ℝ) + 2 * s + 1) (hr : log (r : ℝ) ≤ 8 * s + 1)
    (hHp : 0 < H) (hrp : 0 < r) (hp : 0 < p) :
    2 * H ≤ p ∧ n / 2 + r < n ∧ 3 * r ≤ exp (log (n : ℝ) / 2) := by
  have hr' : (3 : ℝ) * r ≤ exp (log (n : ℝ) / 2) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (by positivity)]
    linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨?_, ?_, hr'⟩
  · have ht : (2 : ℝ) * H ≤ p := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity)]
      linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    exact_mod_cast ht
  · have he : (3 : ℝ) * r ≤ n := hr'.trans
      ((le_log_iff_exp_le (by positivity : (0 : ℝ) < n)).mp (by linarith))
    have : 3 * r ≤ n := by exact_mod_cast he
    omega

lemma doubling_parameter {n H r : ℕ} {s ε : ℝ} (hn : 0 < n) (hHp : 0 < H) (hrp : 0 < r)
    (hs : 100 ≤ s) (he : 50 * s ≤ ε * log (n : ℝ))
    (hH : log (H : ℝ) ≤ log (n : ℝ) + 2 * s + 1) (hr : log (r : ℝ) ≤ 8 * s + 1) :
    (H : ℝ) * (r + 2 : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 + ε) := by
  rw [rpow_def_of_pos (by positivity), ← log_le_iff_le_exp (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  norm_num
  linarith [log_add_two_le hrp]

lemma cover_size {p n H r : ℕ} {s E : ℝ} (hn : 0 < n) (hHp : 0 < H) (hrp : 0 < r)
    (hs : 100 ≤ s) (hX : 1 < log (p : ℝ)) (hlog : log (log (p : ℝ)) ≤ s)
    (hH : log (H : ℝ) ≤ log (n : ℝ) + 2 * s + 1) (hr : 8 * s ≤ log (r : ℝ))
    (he : E ≤ s) :
    24 * log (p : ℝ) * exp E * H ≤ (r : ℝ) * n := by
  have hX' : 0 < log (p : ℝ) := by linarith
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp]
  linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 24)]

lemma load_parameter {K C Y : ℝ} (hK : 100 ≤ K) (hC : K + 2 ≤ C) (hy : 2 < Y) :
    exp (K * Y) + ↑⌈8 * Y⌉₊ ≤ exp (C * Y) := by
  have hk : (↑⌈8 * Y⌉₊ : ℝ) ≤ exp (K * Y) := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 8 * Y by linarith)
    nlinarith [add_one_le_exp (K * Y)]
  calc
    _ ≤ exp (K * Y) * exp 1 := by nlinarith [exp_one_gt_d9, exp_pos (K * Y)]
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith

end KonyGap
