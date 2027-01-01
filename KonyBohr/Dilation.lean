/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Parameters
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.ZMod.Basic

/-! # Simultaneous approximation along a growing set of translates -/

public section

noncomputable section

open Finset Real

namespace KonyBohr
open scoped Pointwise

variable {p n m Q t : ℕ} {x y : ZMod p}

/-- A residue admitting a signed representative of absolute value at most `n`. -/
@[expose] def Short (n : ℕ) (x : ZMod p) := ∃ a : ℤ, (a : ZMod p) = x ∧ |a| ≤ (n : ℤ)

lemma Short.mono (h : Short n x) (hn : n ≤ m) : Short m x := by
  obtain ⟨a, rfl, ha⟩ := h
  exact ⟨a, rfl, ha.trans (by exact_mod_cast hn)⟩

lemma Short.add (hx : Short n x) (hy : Short m y) : Short (n + m) (x + y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact ⟨a + b, Int.cast_add _ _, by push_cast; exact (abs_add_le _ _).trans (add_le_add ha hb)⟩

lemma Short.sub (hx : Short n x) (hy : Short m y) : Short (n + m) (x - y) := by
  obtain ⟨a, rfl, ha⟩ := hx
  obtain ⟨b, rfl, hb⟩ := hy
  exact ⟨a - b, Int.cast_sub _ _, by push_cast; exact (abs_sub _ _).trans (add_le_add ha hb)⟩

variable [NeZero p]

lemma bin_close (a b : ZMod p) {w : ℕ} (h : a.val / (w + 1) = b.val / (w + 1)) :
    Short w (a - b) := by
  refine ⟨(a.val : ℤ) - b.val, by simp, ?_⟩
  have ha := Nat.div_add_mod a.val (w + 1)
  have hb := Nat.div_add_mod b.val (w + 1)
  have ha' := Nat.mod_lt a.val (Nat.succ_pos w)
  have hb' := Nat.mod_lt b.val (Nat.succ_pos w)
  rw [Nat.succ_eq_add_one] at ha' hb'
  rw [h] at ha
  rw [abs_sub_le_iff]
  omega

lemma restrict_multipliers (d : ZMod p) {P : Finset (ZMod p)}
    (hQ : 0 < Q) (hP : Q ^ (m + 1) < P.card) :
    ∃ R ⊆ P, Q ^ m < R.card ∧ ∀ i ∈ R, ∀ j ∈ R, Short (p / Q) ((i - j) * d) := by
  let f := fun i : ZMod p => (i * d).val / (p / Q + 1)
  have hf (i : ZMod p) (_ : i ∈ P) : f i ∈ range Q :=
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      ((ZMod.val_lt _).trans (Nat.lt_mul_div_succ p hQ)))
  rw [pow_succ'] at hP
  have hP' : (range Q).card * Q ^ m < P.card := by simpa using hP
  obtain ⟨u, _, hu⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hP'
  refine ⟨_, filter_subset _ _, hu, fun i hi j hj => ?_⟩
  rw [sub_mul]
  exact bin_close _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

omit [NeZero p] in
/-- If every difference can be realized inside the same set of translates, bounds on
those translates control every difference. -/
lemma short_of_overlap {B P S : Finset (ZMod p)} {w : ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ B, z + (x - y) ∈ B) (hP : 1 < P.card)
    (hc : ∀ i ∈ P, ∀ j ∈ P, ∀ z ∈ B, Short w ((i - j) * z)) :
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S, Short (2 * w) (r * (x - y)) := by
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hP
  refine ⟨i - j, sub_ne_zero.mpr hij, fun x hx y hy => ?_⟩
  obtain ⟨z, hz, hz'⟩ := h x hx y hy
  have hb := (hc i hi j hj _ hz').sub (hc i hi j hj z hz)
  rw [mul_add, add_sub_cancel_left] at hb
  rwa [two_mul]

lemma crowded {B : Finset (ZMod p)} {W : ZMod p → ℝ} {a e : ℝ}
    (hn : ∀ z, 0 ≤ W z) (hm : ∑ z, W z < (2 : ℝ) ^ t * (a - t * e))
    (hc : B.card = 2 ^ t) (hw : ∀ z ∈ B, a - t * e ≤ W z) : False := by
  have hu : ∑ z ∈ B, W z ≤ ∑ z, W z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hn z
  have hl := sum_le_sum hw
  rw [sum_const, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat] at hl
  exact hm.not_ge (hl.trans hu)

/-- Maintain a set of `2^k` translates and more than `Q^(t-k)` trial multipliers.
At each step either every difference is covered, or adjoining a new difference doubles
the translates and costs at most a factor of `Q` in the multipliers. -/
theorem compress {S : Finset (ZMod p)} {W : ZMod p → ℝ} {a e : ℝ}
    (hQ : 0 < Q) (hp : Q ^ t < p) (he : 0 ≤ e)
    (hn : ∀ z, 0 ≤ W z) (h0 : a ≤ W 0)
    (hm : ∑ z, W z < (2 : ℝ) ^ t * (a - t * e))
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ z, W z - e ≤ W (z + (x - y))) :
    ∃ r : ZMod p, r ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S,
      Short (2 * (t * (p / Q))) (r * (x - y)) := by
  have aux (m k : ℕ) (B P : Finset (ZMod p)) (ht : k + m = t)
      (hc : B.card = 2 ^ k) (hw : ∀ z ∈ B, a - k * e ≤ W z)
      (hP : Q ^ m < P.card)
      (hd : ∀ i ∈ P, ∀ j ∈ P, ∀ z ∈ B, Short (k * (p / Q)) ((i - j) * z)) :
      ∃ r : ZMod p, r ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S,
        Short (2 * (t * (p / Q))) (r * (x - y)) := by
    induction m generalizing k B P with
    | zero =>
      rw [Nat.add_zero] at ht
      subst k
      exact (crowded hn hm hc hw).elim
    | succ m ih =>
      by_cases h : ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ B, z + (x - y) ∈ B
      · have hp' := lt_of_le_of_lt (Nat.one_le_pow _ _ hQ) hP
        obtain ⟨r, hr, hr'⟩ := short_of_overlap h hp' hd
        exact ⟨r, hr, fun x hx y hy => (hr' x hx y hy).mono
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))⟩
      push Not at h
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      let g := fun z => z + (x - y)
      have dis : Disjoint B (B.image g) := by
        refine disjoint_left.mpr fun z hz hmem => ?_
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hmem
        exact hxy u hu hz
      obtain ⟨R, hR, hcR, hgood⟩ := restrict_multipliers (x - y) hQ hP
      refine ih (k + 1) (B ∪ B.image g) R (by omega) ?_ ?_ hcR ?_
      · rw [card_union_of_disjoint dis,
          card_image_of_injective _ (show Function.Injective g from add_left_injective _),
          hc, pow_succ, Nat.mul_two]
      · intro z hz
        rw [Nat.cast_add, Nat.cast_one]
        rcases mem_union.mp hz with hz | hz
        · linarith only [hw z hz, he]
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        unfold g
        linarith only [hw u hu, hs x hx y hy u]
      · intro i hi j hj z hz
        have hd' := hd i (hR hi) j (hR hj)
        rw [Nat.succ_mul]
        rcases mem_union.mp hz with hz | hz
        · exact (hd' z hz).mono (Nat.le_add_right _ _)
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        unfold g
        rw [mul_add]
        exact (hd' u hu).add (hgood _ hi _ hj)
  refine aux t 0 {0} univ (by simp) (by simp) (by simpa) (by simpa [ZMod.card] using hp) ?_
  intro i _ j _ z hz
  rw [mem_singleton.mp hz, mul_zero]
  exact ⟨0, by simp, by simp⟩

end KonyBohr
