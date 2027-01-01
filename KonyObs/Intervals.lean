/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Load
public import KonyObs.Scales

/-! # Simultaneous control over all multipliers and interval starts -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {p m d k : ℕ} [Fact p.Prime]

/-- Generators exceeding the bound at some nonzero multiplier and interval start. -/
def overloaded (m d p H : ℕ) [Fact p.Prime] (E : ℝ) :=
  ((univ.erase (0 : ZMod p)) ×ˢ univ).biUnion fun z : ZMod p × ZMod p =>
    univ.filter fun g : Fin d → ZMod p =>
      exp E < ((hits m g z.1 (cyclicInterval z.2 (2 * (p / H) + 1))).card : ℝ)

omit [Fact p.Prime] in
/-- An upper bound for the nominal width also bounds the number of distinct residues. -/
lemma interval_width {H : ℕ} (hH : 2 * H ≤ p) (t : ZMod p) :
    2 * ((cyclicInterval t (2 * (p / H) + 1)).card : ℝ) * H ≤ 5 * p := by
  have hc : (cyclicInterval t (2 * (p / H) + 1)).card ≤ 2 * (p / H) + 1 :=
    card_image_le.trans (card_range _).le
  have hw := Nat.mul_le_mul_right H hc
  have hd := Nat.div_mul_le_self p H
  rw [add_mul, one_mul, mul_assoc] at hw
  exact_mod_cast (show 2 * (cyclicInterval t (2 * (p / H) + 1)).card * H ≤ 5 * p by
    rw [mul_assoc]; omega)

/-- The union over the multiplier and the interval start costs at most one quarter
of all generators at a given scale. -/
lemma card_overloaded {H : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p) (hnH : m ^ d ≤ H)
    (hH : 2 * H ≤ p) {E : ℝ}
    (hz : ∃ z, 2 * log m < z ∧ z + 3 * log m ≤ E ∧
      2 * log p * log m ≤ z * (z + log ((H : ℝ) / (m : ℝ) ^ d))) :
    4 * (overloaded m d p H E).card ≤ p ^ d := by
  obtain ⟨z, hz, hE, hr⟩ := hz
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp' : (0 : ℝ) < m := by linarith
  have hn : (0 : ℝ) < (m : ℝ) ^ d := by positivity
  have hnH' : (m : ℝ) ^ d ≤ H := by exact_mod_cast hnH
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hb := log_nonneg ((one_le_div hn).mpr hnH')
  obtain ⟨k, hk, hkm, hkr⟩ := ceil_rank (log_pos (by linarith)) hz hb hr
  have h8 : 8 * exp z ≤ exp E := by
    calc
      _ ≤ (m : ℝ) ^ 3 * exp z := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le (by gcongr)
      _ = exp (z + 3 * log m) := by
        rw [exp_add, mul_comm, show (3 : ℝ) = ↑(3 : ℕ) by norm_num, exp_nat_mul, exp_log hmp']
      _ ≤ _ := exp_le_exp.mpr hE
  have hF : 2 * (m : ℝ) ^ (k - 1) ≤ exp E := by
    have he := exp_le_exp.mpr hkm
    rw [exp_nat_mul, exp_log hmp'] at he
    exact le_trans (mul_le_mul (by norm_num) he (by positivity) (by norm_num)) h8
  let s := (univ.erase (0 : ZMod p)) ×ˢ (univ : Finset (ZMod p))
  let B (u : ZMod p × ZMod p) := univ.filter fun g : Fin d → ZMod p =>
    exp E < ((hits m g u.1 (cyclicInterval u.2 (2 * (p / H) + 1))).card : ℝ)
  have hs : s.card ≤ p ^ 2 := by simpa [ZMod.card, sq] using card_le_univ s
  have hu (u) (hu : u ∈ s) : 4 * p ^ 2 * (B u).card ≤ p ^ d := by
    have hρ := (mem_erase.mp (mem_product.mp hu).1).1
    exact card_large_load hm hmp u.1 hρ _ hF (scale_bound hn (hn.trans_le hnH')
      (by exact_mod_cast hp) (Nat.cast_nonneg _) (interval_width hH u.2) hk h8 hkr)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
  calc
    _ = 4 * p ^ 2 * (s.biUnion B).card := by unfold overloaded; dsimp [s, B]; ring
    _ ≤ 4 * p ^ 2 * ∑ u ∈ s, (B u).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _u ∈ s, p ^ d := by rw [mul_sum]; exact sum_le_sum hu
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (p ^ d) hs

/-- Shortening the interval can only remove points. Taking the image forgets any
multiplicity with which an input contributes to the count. -/
lemma load_of_not_overloaded {H : ℕ} {E : ℝ} {g : Fin d → ZMod p}
    (hg : g ∉ overloaded m d p H E) {ρ : ZMod p} (hρ : ρ ≠ 0)
    (t : ZMod p) {ℓ : ℕ} (hℓ : ℓ ≤ 2 * (p / H) + 1) :
    (((univ.image (boxMap m g)).image (ρ * ·) ∩ cyclicInterval t ℓ).card : ℝ) ≤ exp E := by
  let I := cyclicInterval t (2 * (p / H) + 1)
  have h : ((hits m g ρ I).card : ℝ) ≤ exp E := by
    by_contra! h
    exact hg (mem_biUnion.mpr ⟨(ρ, t), mem_product.mpr
      ⟨mem_erase.mpr ⟨hρ, mem_univ _⟩, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  have hs : (univ.image (boxMap m g)).image (ρ * ·) ∩ cyclicInterval t ℓ ⊆
      (hits m g ρ I).image (fun x => ρ * boxMap m g x) := by
    intro y hy
    obtain ⟨hy, hi⟩ := mem_inter.mp hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx,
      image_mono (fun j : ℕ => t + (j : ZMod p)) (range_mono hℓ) hi⟩, rfl⟩
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans h

end KonyObs
