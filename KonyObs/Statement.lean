/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Dilations of finite progressions in a prime cyclic group -/

public section

open Finset Real
open scoped Pointwise

namespace KonyObs

/-- Reduce each of the `d` digits in `{0, …, m − 1}` modulo `p`. -/
@[expose] def digitVector {m d : ℕ} (p : ℕ) (x : Fin d → Fin m) : Fin d → ZMod p :=
  fun i => ((x i).val : ZMod p)

/-- Parametrize a progression of side length `m` by its digits. -/
@[expose] def boxMap {p d : ℕ} (m : ℕ) (g : Fin d → ZMod p) (x : Fin d → Fin m) : ZMod p :=
  dotProduct g (digitVector p x)

/-- The `ℓ` consecutive residues starting at `t`, with wraparound modulo `p`. -/
@[expose] def cyclicInterval {p : ℕ} (t : ZMod p) (ℓ : ℕ) : Finset (ZMod p) :=
  (range ℓ).image fun j : ℕ => t + (j : ZMod p)

/-- If `U` contains at least `2 * m ^ (k - 1)` points of the box, at least
`(|U| / 2)^k` ordered `k`-tuples in `U` are linearly independent modulo `p`. -/
theorem card_independent_tuples {p : ℕ} [Fact p.Prime] {m d k : ℕ}
    (hm : 2 ≤ m) (hmp : m ≤ p) (hk : 1 ≤ k) (hkd : k ≤ d)
    (U : Finset (Fin d → Fin m)) (hU : 2 * m ^ (k - 1) ≤ U.card) :
    U.card ^ k ≤ 2 ^ k * {x : Fin k → U |
      LinearIndependent (ZMod p) (fun i => digitVector p (x i).val)}.ncard := by
  sorry

/-- One choice of generators is injective on the doubled box and bounds the
occupancy of every cyclic interval in every nonzero dilate. The two interval
lengths use the sizes of the progression and its sumset respectively. -/
theorem exists_sparse_progression :
    ∀ m d p : ℕ, 2 ≤ m → 1 ≤ d → p.Prime → (m ^ d) ^ 4 ≤ p →
      ∃ g : Fin d → ZMod p, Function.Injective (boxMap (2 * m - 1) g) ∧
        let A := univ.image (boxMap m g)
        let n := m ^ d
        let N := (2 * m - 1) ^ d
        A.card = n ∧ (A + A).card = N ∧
          ∀ ρ : ZMod p, ρ ≠ 0 → ∀ (t : ZMod p) (ℓ : ℕ),
            let count := (A.image (ρ * ·) ∩ cyclicInterval t ℓ).card
            (ℓ ≤ 2 * (p / n) + 1 →
              (count : ℝ) ≤ exp (3 * √(log (m : ℝ)) * √(log (p : ℝ)))) ∧
            (ℓ ≤ 2 * (p / N) + 1 →
              (count : ℝ) ≤ exp (3 * log (m : ℝ) * log (p : ℝ) / log ((N : ℝ) / n))) := by
  sorry

/-- Every injectively parametrized box of size `n` contains `m^r` points whose
differences have a common nonzero dilation with signed representatives
of absolute value less than `p / n²`, provided `n^(4r) ≤ p` and `1 ≤ r ≤ d`. -/
theorem exists_short_subset_of_box :
    ∀ m d p r : ℕ, 2 ≤ m → 1 ≤ r → r ≤ d → p.Prime → (m ^ d) ^ (4 * r) ≤ p →
      ∀ g : Fin d → ZMod p, Function.Injective (boxMap m g) →
        let A := univ.image (boxMap m g)
        let n := m ^ d
        ∃ S : Finset (ZMod p), S ⊆ A ∧ S.card = m ^ r ∧
          ∃ ρ : ZMod p, ρ ≠ 0 ∧ ∀ u ∈ S, ∀ v ∈ S,
            ∃ a : ℤ, (a : ZMod p) = ρ * (u - v) ∧ a.natAbs * n ^ 2 < p := by
  sorry

end KonyObs
