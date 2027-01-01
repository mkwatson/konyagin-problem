/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyGap.Uniform
import Mathlib.Tactic.Abel

/-!
# Interval counts and gaps of dilated sumsets

A single new point in a set puts a translate of the old set into its sumset.
We start with a progression whose dilates have few points in short intervals.
If we add enough shifts to fill the gaps between sums, we can still keep the
shifts themselves sparse. The two competing requirements are quantified in
`KonyGap.Proved.exists_thin_shifts`.

Three constructions use this observation. The first needs only one sum in each
interval. For the majority theorem we distribute whole translates evenly and
count incidences after deletion. For the uniformity theorem we distribute the
mixed sums evenly and bound the contribution of the other sums separately.
All estimates count functions from a finite index set into the field, so the
draws are independent before the exceptional sets are discarded.
-/

public section

open Finset Real
open scoped Pointwise
open KonyBohr KonyObs

namespace KonyGap

namespace Proved

/-- Average twice, first to retain points and then to bound their differences. -/
theorem exists_subsets_below_half {p : ℕ} [NeZero p] (A : Finset (ZMod p))
    {t : ℕ} (ht : 2 * t < p) :
    ∃ F ⊆ A, t * A.card ≤ p * F.card ∧
      ∃ S ⊆ F, (p - 2 * t) * F.card ≤ p * S.card ∧ FitsGap F S 1 := by
  obtain ⟨a, ha⟩ := exists_dense_interval A (show t ≤ p by omega)
  let F := A ∩ cyclicInterval a t
  obtain ⟨b, hb⟩ := exists_dense_interval F (Nat.sub_le p (2 * t))
  refine ⟨F, inter_subset_left, ha, _, inter_subset_left, hb,
    a + a + ↑(2 * t), p - 2 * t, ?_, ?_⟩
  · simpa using gap_of_subset_interval ht a (F := F) inter_subset_right
  · intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hu).2
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_inter.mp hv).2
    simp only [mem_range] at hi hj
    refine ⟨(i : ℤ) - j, by push_cast; ring, ?_⟩
    rw [abs_le]
    omega

example : @exists_subsets_below_half = @KonyGap.exists_subsets_below_half := rfl

end Proved

namespace Proved

/-- Choose shifts whose mixed sums hit every test interval while the shifts remain sparse. -/
theorem exists_thin_shifts {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p))
    {w r k : ℕ} {M : ℝ} (hM : 0 < M)
    (hB : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p,
      ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (hcover : 4 * p * log (p : ℝ) * M ≤ (r : ℝ) * B.card * w)
    (hthin : 2 * p ^ 2 * (r * (2 * w + 1)) ^ k ≤ p ^ k) :
    ∃ R : Finset (ZMod p), R.card ≤ r ∧ ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p,
      ((B + R).image (ρ * ·) ∩ cyclicInterval t w).Nonempty ∧
      (R.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card < k := by
  have hp := (Fact.out : p.Prime).one_lt
  have hlog : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp)
  have hr : 0 < r := by
    by_contra! h
    have : 0 < (r : ℝ) * B.card * w := lt_of_lt_of_le (by positivity) hcover
    simp [Nat.eq_zero_of_le_zero h] at this
  have hw := (width_lt hr hthin).le
  let s := univ.filter (fun a : ZMod p × ZMod p => a.1 ≠ 0)
  let Q (a : ZMod p × ZMod p) : Finset (ZMod p) :=
    {x | B.image (a.1 * ·) ∩ cyclicInterval (a.2 - a.1 * x) w = ∅}
  let T (a : ZMod p × ZMod p) : Finset (ZMod p) :=
    {x | a.1 * x ∈ cyclicInterval a.2 (2 * w + 1)}
  have hs : s.card ≤ p ^ 2 := by simpa [ZMod.card, sq] using card_le_univ s
  have hQ (a) (ha : a ∈ s) : 2 * p ^ 2 * (Q a).card ^ r < p ^ r := by
    have hρ := (mem_filter.mp ha).2
    exact miss_shifts B hM hw hp hcover (mul_right_injective₀ hρ) (hB a.1 hρ)
      ((Equiv.mulLeft₀ a.1 hρ).trans (Equiv.subLeft a.2))
  have hT (a) (ha : a ∈ s) : (T a).card ≤ 2 * w + 1 := by
    have hρ := (mem_filter.mp ha).2
    calc
      _ ≤ (cyclicInterval a.2 (2 * w + 1)).card :=
        card_le_card_of_injOn (a.1 * ·) (fun _ hx => (mem_filter.mp hx).2)
          (mul_right_injective₀ hρ).injOn
      _ ≤ _ := card_image_le.trans (card_range _).le
  obtain ⟨g, hg⟩ := exists_draws s hs Q T hQ hT hthin
  refine ⟨univ.image g, card_image_le.trans (by simp), fun ρ hρ t => ?_⟩
  obtain ⟨⟨i, hi⟩, hcount⟩ := hg (ρ, t) (mem_filter.mpr ⟨mem_univ _, hρ⟩)
  refine ⟨?_, (card_dilated_inter_le g ρ _).trans_lt ?_⟩
  · simp only [Q, mem_filter, mem_univ, true_and] at hi
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hi
    obtain ⟨hu, hj⟩ := mem_inter.mp hx
    obtain ⟨u, hub, rfl⟩ := mem_image.mp hu
    obtain ⟨j, hj, he⟩ := mem_image.mp hj
    refine ⟨ρ * (u + g i), mem_inter.mpr ⟨mem_image_of_mem _
      (mem_add.mpr ⟨u, hub, g i, mem_image_of_mem _ (mem_univ i), rfl⟩), ?_⟩⟩
    exact mem_image.mpr ⟨j, hj, by rw [mul_add, ← he]; abel⟩
  · simpa [T] using hcount

example : @exists_thin_shifts = @KonyGap.exists_thin_shifts := rfl

end Proved

/-- The finite construction for a box with a given bound on its interval counts. -/
lemma obstruction_of_box {p : ℕ} [Fact p.Prime] {n r k w : ℕ} {M U V : ℝ} (hp : 2 < p)
    (hn : n ^ 2 < p) (hr : n / 2 + r < n) (hM : 0 < M)
    (hcover : 4 * p * log (p : ℝ) * M ≤ (r : ℝ) * ↑(n / 2) * w)
    (hthin : 2 * p ^ 2 * (r * (2 * w + 1)) ^ k ≤ p ^ k)
    (hload : M + k ≤ U) (P : Finset (ZMod p)) (hP : 0 ∈ P) (hc : n ≤ P.card)
    (hD : ((P + P).card : ℝ) * (r + 2 : ℝ) ^ 2 ≤ V)
    (hI : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t,
      (((P + P).image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ M) :
    ∃ A : Finset (ZMod p), A.card = n ∧
      ((A + A).card : ℝ) ≤ V ∧
      (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
      ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap A S ρ → (S.card : ℝ) ≤ U := by
  obtain ⟨B, hb, hsize⟩ := exists_subset_card_eq ((Nat.div_le_self n 2).trans hc)
  have hsub : P ⊆ P + P := subset_add_right P hP
  have hB (ρ : ZMod p) (hρ : ρ ≠ 0) (t : ZMod p) :
      ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M := by
    refine le_trans ?_ (hI ρ hρ t)
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (image_subset_image (hb.trans hsub))
      (image_subset_image (range_mono (by omega)))))
  obtain ⟨R, hR, hh⟩ := Proved.exists_thin_shifts B hM hB (by rwa [hsize]) hthin
  obtain ⟨A, hA, hadd, hu, hhit, hthin'⟩ := fill_box hn hp hP hc hb (by omega) hR
  refine ⟨A, hA, le_trans (by exact_mod_cast hadd) hD, hu, ?_⟩
  intro ρ hρ S hs hg
  have hi := mul_right_injective₀ hρ
  refine card_le_of_fitsGap (w := w) hi (le_trans (by positivity) hload) ?_ ?_ hs hg
  · intro t
    let I := cyclicInterval t (2 * w + 1)
    have hP' : ((P.image (ρ * ·) ∩ I).card : ℝ) ≤ M :=
      (Nat.cast_le.mpr (card_le_card (inter_subset_inter (image_subset_image hsub)
        (Subset.refl I)))).trans (hI ρ hρ t)
    have hle := (hthin' ρ I).trans (show _ ≤ (P.image (ρ * ·) ∩ I).card + k by
      have : (R.image (ρ * ·) ∩ I).card < k := (hh ρ hρ t).2
      omega)
    refine (Nat.cast_le.mpr hle).trans ?_
    rw [Nat.cast_add]
    exact (add_le_add_left hP' _).trans hload
  · intro t
    exact (hh ρ hρ t).1.mono (inter_subset_inter (image_subset_image hhit) (Subset.refl _))

namespace Proved

/-- Small doubling allows every subset fitting a gap to be small in every nonzero dilate. -/
theorem exists_largest_gap_obstruction :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ p n : ℕ, p.Prime → n ^ 2 < p → C * √(log (p : ℝ)) ≤ log (n : ℝ) →
        ∃ A : Finset (ZMod p), A.card = n ∧
          ((A + A).card : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
          (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
          ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap A S ρ →
            (S.card : ℝ) ≤ exp (C * log (p : ℝ) / log (n : ℝ)) := by
  intro ε he
  obtain ⟨δ, m, K, C, hδ, hsmall, hε, hm, ha, hKδ, hK, hC, hKC⟩ :=
    exists_positive_scale he
  refine ⟨C, by linarith, ?_⟩
  intro p n hp hn hl
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn', hx, hxL, hy, hk, hE, hlog⟩ :=
    scales_of_range hp hn hK hC hδ hsmall hKC hl
  let L := log (n : ℝ)
  let Y := log (p : ℝ) / L
  let s := δ * L
  let H := ⌈exp (L + 2 * s)⌉₊
  let r := ⌈exp (8 * s)⌉₊
  let k := ⌈8 * Y⌉₊
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hs : 100 ≤ s := hK.trans hk
  have hs' : 100 * s ≤ L := by unfold s; nlinarith
  have hHp : 0 < H := Nat.ceil_pos.mpr (exp_pos _)
  have hrp : 0 < r := Nat.ceil_pos.mpr (exp_pos _)
  have hH := log_ceil_exp (by linarith : 0 ≤ L + 2 * s)
  have hr := log_ceil_exp (by linarith : 0 ≤ 8 * s)
  obtain ⟨hHp', hrn, hr'⟩ := rounding_bounds hn' hxL hs hs' hH.2 hr.2 hHp hrp hp.pos
  have hmL : 10 * log (m : ℝ) ≤ s := by
    change K ≤ s at hk
    nlinarith only [hKδ, hsmall, hK, hk]
  obtain ⟨P, hP, hc, hadd, hi⟩ := exists_sparse_box hn hn' hm ha hδ hsmall hKδ hmL
    (by rw [mul_assoc]; exact hH.1) hHp' hHp
  have hcover := cover_parameters (show 2 ≤ n by omega) hHp hHp' (exp_pos _)
    (cover_size (by omega : 0 < n) hHp hrp hs hx hlog hH.2 hr.1 hE)
  have ht : 3 * r * exp (L / 2) ≤ H := by
    calc
      _ ≤ exp (L / 2) * exp (L / 2) := mul_le_mul_of_nonneg_right hr' (exp_pos _).le
      _ ≤ _ := by rw [← exp_add, ← le_log_iff_exp_le (by positivity)]; linarith [hH.1]
  have hthin := thin_parameters hp.two_le hHp hHp' ht (k := k) (by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (8 * Y)) hL.le
    unfold Y at h
    rw [mul_assoc, div_mul_cancel₀ _ hL.ne'] at h
    linarith)
  have hD := doubling_parameter (by omega : 0 < n) hHp hrp hs
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε hL.le :
      50 * s ≤ ε * log (n : ℝ)) hH.2 hr.2
  simp_rw [mul_div_assoc C]
  exact obstruction_of_box (by nlinarith only [hn, hn']) hn hrn (exp_pos _) hcover hthin
    (load_parameter hK hC hy) P hP hc
    ((mul_le_mul_of_nonneg_right hadd (sq_nonneg _)).trans hD) hi

example : exists_largest_gap_obstruction = KonyGap.exists_largest_gap_obstruction := rfl

end Proved

namespace Proved

/-- Recomputing the sumset after deletion still gives a bound for subsets of the original set. -/
theorem exists_majority_obstruction :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ p n : ℕ, p.Prime → n ^ 2 < p → C * √(log (p : ℝ)) ≤ log (n : ℝ) →
        ∃ A : Finset (ZMod p), A.card = n ∧
          ((A + A).card : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
          (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
          ∀ F ⊆ A, (1 + 1 / log (p : ℝ)) * n < 2 * (F.card : ℝ) →
            ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap F S ρ →
              (S.card : ℝ) ≤ exp (C * √(log (p : ℝ))) := by
  intro ε he
  obtain ⟨δ, m, K, C, hδ, hsmall, hε, hm, ha, hKδ, hK, hC, hKC⟩ :=
    exists_positive_scale he
  refine ⟨10 * C, by linarith, ?_⟩
  intro p n hp hn hl
  let : Fact p.Prime := ⟨hp⟩
  have hl' : C * √(log (p : ℝ)) ≤ log (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ 10 * C) (sqrt_nonneg _)).trans hl
  obtain ⟨hn', hx, _⟩ := scales_of_range hp hn hK hC hδ hsmall hKC hl'
  have hE := (mul_le_mul_of_nonneg_right hKC (sqrt_nonneg (log (p : ℝ)))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl' hδ.le :
      δ * C * √(log (p : ℝ)) ≤ δ * log (n : ℝ))
  have hK' : 10 * (log (m : ℝ) + 1) ≤ K := by nlinarith
  have hs : 1 ≤ √(log (p : ℝ)) := by
    nlinarith [sq_sqrt (show 0 ≤ log (p : ℝ) by linarith), sqrt_nonneg (log (p : ℝ))]
  have he' : K ≤ K * √(log (p : ℝ)) := le_mul_of_one_le_right (by linarith) hs
  obtain ⟨d, hd, hb, hb', hD⟩ := majority_digits (by omega : 0 < n) hm ha hδ hsmall
    (by linarith) (hK.trans he') hE
  exact majority_conclusion hn hn' hx hm hd hK hK' (by linarith) hsmall hε hE hb hb' hD

example : exists_majority_obstruction = KonyGap.exists_majority_obstruction := rfl

end Proved

namespace Proved

/-- All intervals above one common scale have the asserted relative error in every dilate. -/
theorem exists_uniform_sumset :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ p n : ℕ, p.Prime → n ^ 2 < p → C * √(log (p : ℝ)) ≤ log (n : ℝ) →
        ∃ A : Finset (ZMod p), A.card = n ∧
          let D := A + A
          let X := log (p : ℝ)
          let U := exp (C * X / log (n : ℝ))
          (D.card : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
          (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
          ∃ w ∈ Icc 1 p, (w : ℝ) * D.card ≤ p * X ^ 4 * U ∧
            ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p,
              ((A.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card : ℝ) ≤ U ∧
              ∀ ℓ ∈ Icc w p,
                let count := (D.image (ρ * ·) ∩ cyclicInterval t ℓ).card
                let mean := (ℓ : ℝ) * D.card / p
                |(count : ℝ) - mean| ≤ mean / X := by
  intro ε he
  obtain ⟨δ, m, K, C, hδ, hsmall, hε, hm, ha, hKδ, hK, hC, hKC⟩ :=
    exists_positive_scale he
  refine ⟨C, by linarith, ?_⟩
  intro p n hp hn hl
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hn', hx, hxL, hy, hk, hE, _⟩ :=
    scales_of_range hp hn hK hC hδ hsmall hKC hl
  let L := log (n : ℝ)
  let X := log (p : ℝ)
  let Y := X / L
  let E := K * Y
  let s := δ * L
  let H := ⌈exp (L + 2 * s)⌉₊
  let k := ⌈8 * Y⌉₊
  have hL : 0 < L := log_pos (by exact_mod_cast (show 1 < n by omega))
  have hX : 0 < X := by unfold X; linarith
  have hs : 100 ≤ s := hK.trans hk
  have hs' : 100 * s ≤ L := by unfold s; nlinarith only [hsmall, hL]
  have hHp : 0 < H := Nat.ceil_pos.mpr (exp_pos _)
  have hH := log_ceil_exp (by linarith : 0 ≤ L + 2 * s)
  have hHn : L ≤ log (H : ℝ) := by unfold H; linarith only [hH.1, hs]
  change 2 < Y at hy
  change E ≤ s at hE
  have hE' : 100 ≤ E := by unfold E; nlinarith only [hy, hK]
  have hlog : log X ≤ s / 10 := by
    have h := (mul_le_mul_of_nonneg_right hKC (sqrt_nonneg X)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hδ.le : δ * C * √X ≤ s)
    nlinarith only [log_sqrt_bound hX, h, hK, sqrt_nonneg X]
  obtain ⟨r, hr, hru, hrlo, hrhi⟩ := shift_budget (by omega : 0 < n) hHp hx hE' hE
    hlog hHn hH.2
  have hHp' := (rounding_bounds hn' hxL hs hs' hH.2 hru hHp hr hp.pos).1
  obtain ⟨hb, hb', hthin⟩ := box_remainder hn' hr hs hs' hru
  have hcost := budget_product hn (by omega : 0 < n - r - 1) hr hHp hs' hs hb'
    (by linarith only [hs, hH.2]) (by linarith only [hs, hru])
  have hD := doubling_parameter (by omega : 0 < n) hHp hr hs
    (by unfold s L; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε hL.le :
      50 * s ≤ ε * log (n : ℝ)) hH.2 hru
  have hmL : 10 * log (m : ℝ) ≤ s := by
    change K ≤ s at hk
    nlinarith only [hKδ, hsmall, hK, hk]
  obtain ⟨P, hP, hc, hadd, hi⟩ := exists_sparse_box hn hn' hm ha hδ hsmall hKδ hmL
    (by rw [mul_assoc]; exact hH.1) hHp' hHp
  have hnh := (log_le_log_iff (by positivity) (by positivity)).mp hHn
  have ht := thin_parameters hp.two_le hHp hHp' (hthin.trans hnh) (k := k) (by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (8 * Y)) hL.le
    unfold Y at h
    rw [mul_assoc, div_mul_cancel₀ _ hL.ne'] at h
    change 6 * X ≤ _
    linarith only [h, hX])
  obtain ⟨hm', hk', hu, hu'⟩ := pair_parameters hK hy
    (by nlinarith only [hsmall, hKC, hK, hC] : 3 * K ≤ C)
  have hscale := uniform_scale (p := p) hX (exp_pos E) hu' hrhi
  have hmean := uniform_mean hp.pos hHp hHp' hb hrlo
  simp_rw [mul_div_assoc C]
  exact uniform_of_box (by nlinarith only [hn', hn]) hx hn (by omega)
    (mem_Icc.mpr ⟨Nat.div_pos (by omega) hHp, Nat.div_le_self _ _⟩)
    hcost hm' (Nat.ceil_pos.mpr (by linarith : 0 < 8 * Y)) hk' ht hu hD hmean hscale
    P hP hc hadd hi

example : exists_uniform_sumset = KonyGap.exists_uniform_sumset := rfl

end Proved

end KonyGap
