/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyBohr.Dilation
public import KonyObs.Statement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Subsets fitting a gap of the dilated sumset -/

public section

open Finset Real
open scoped Pointwise
open KonyBohr KonyObs

namespace KonyGap

/-- Some `h` consecutive residues miss the dilated sumset, and every dilated
difference of `S` has a signed representative of absolute value at most `h`. -/
@[expose] def FitsGap {p : ℕ} (A S : Finset (ZMod p)) (ρ : ZMod p) : Prop :=
  ∃ (t : ZMod p) (h : ℕ), Disjoint ((A + A).image (ρ * ·)) (cyclicInterval t h) ∧
    ∀ u ∈ S, ∀ v ∈ S, Short h (ρ * (u - v))

/-- Suppose each translate of a length-`w` interval meets each nonzero dilate
of `B` in at most `M` points. Under the two numerical bounds there are at most
`r` shifts whose translates of `B` together meet every such interval after every
nonzero dilation. Each dilate of the shifts has fewer than `k` points in every
interval of length `2 * w + 1`. -/
theorem exists_thin_shifts {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p))
    {w r k : ℕ} {M : ℝ} (hM : 0 < M)
    (hB : ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p,
      ((B.image (ρ * ·) ∩ cyclicInterval t w).card : ℝ) ≤ M)
    (hcover : 4 * p * log (p : ℝ) * M ≤ (r : ℝ) * B.card * w)
    (hthin : 2 * p ^ 2 * (r * (2 * w + 1)) ^ k ≤ p ^ k) :
    ∃ R : Finset (ZMod p), R.card ≤ r ∧ ∀ ρ : ZMod p, ρ ≠ 0 → ∀ t : ZMod p,
      ((B + R).image (ρ * ·) ∩ cyclicInterval t w).Nonempty ∧
      (R.image (ρ * ·) ∩ cyclicInterval t (2 * w + 1)).card < k := by
  sorry

/-- For each positive `ε` and each indicated size `n` there is a set of that
size with at most `n ^ (1 + ε)` sums and a uniquely represented double.
For every nonzero multiplier, every subset fitting a gap of the dilated
sumset has at most `exp (C * log p / log n)` elements. -/
theorem exists_largest_gap_obstruction :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ p n : ℕ, p.Prime → n ^ 2 < p → C * √(log (p : ℝ)) ≤ log (n : ℝ) →
        ∃ A : Finset (ZMod p), A.card = n ∧
          ((A + A).card : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
          (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
          ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap A S ρ →
            (S.card : ℝ) ≤ exp (C * log (p : ℝ) / log (n : ℝ)) := by
  sorry

/-- In the same size range, one can require a relative error of at most
`1 / log p` for the number of sums in every interval of length at least
`w`, in every nonzero dilate. The bound on `w * D.card` controls this scale
in units of the mean spacing. The dilated set itself has few points in
every interval of length `2 * w + 1`. -/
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
  sorry

/-- The gap may be recomputed after deleting points. One set works for every
retained subset `F` of relative size greater than `(1 + 1 / log p) / 2`.
The subset `S` whose differences fit may use any points of the original set. -/
theorem exists_majority_obstruction :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ p n : ℕ, p.Prime → n ^ 2 < p → C * √(log (p : ℝ)) ≤ log (n : ℝ) →
        ∃ A : Finset (ZMod p), A.card = n ∧
          ((A + A).card : ℝ) ≤ (n : ℝ) ^ (1 + ε) ∧
          (∃ z ∈ A, #{xy ∈ A ×ˢ A | xy.1 + xy.2 = z + z} = 1) ∧
          ∀ F ⊆ A, (1 + 1 / log (p : ℝ)) * n < 2 * (F.card : ℝ) →
            ∀ ρ : ZMod p, ρ ≠ 0 → ∀ S ⊆ A, FitsGap F S ρ →
              (S.card : ℝ) ≤ exp (C * √(log (p : ℝ))) := by
  sorry

/-- For any set one can retain a fraction at least `t / p` and find within
the retained set a fraction at least `(p - 2 * t) / p` fitting a gap of its
sumset at multiplier one. -/
theorem exists_subsets_below_half {p : ℕ} [NeZero p] (A : Finset (ZMod p))
    {t : ℕ} (ht : 2 * t < p) :
    ∃ F ⊆ A, t * A.card ≤ p * F.card ∧
      ∃ S ⊆ F, (p - 2 * t) * F.card ≤ p * S.card ∧ FitsGap F S 1 := by
  sorry

end KonyGap
