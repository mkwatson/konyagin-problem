/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Progression
public import KonyObs.Grid

/-! # Dilations of generalized progressions -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

namespace Proved

/-- Count independent ordered tuples by extending one digit vector at a time. -/
theorem card_independent_tuples {p : ℕ} [Fact p.Prime] {m d k : ℕ}
    (hm : 2 ≤ m) (hmp : m ≤ p) (_hk : 1 ≤ k) (_hkd : k ≤ d)
    (U : Finset (Fin d → Fin m)) (hU : 2 * m ^ (k - 1) ≤ U.card) :
    U.card ^ k ≤ 2 ^ k * {x : Fin k → U |
      LinearIndependent (ZMod p) (fun i => digitVector p (x i).val)}.ncard := by
  classical
  have h := tuples_lower (k := k) hm hmp U fun j hj =>
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega : j ≤ k - 1))).trans hU
  rw [← Set.ncard_coe_finset (tuples p k U)] at h
  simpa only [tuples, coe_filter, mem_univ, true_and] using h

/-- One progression has the prescribed sumset size and satisfies both occupancy
estimates in every nonzero dilation. -/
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
  intro m d p hm hd hp hsize
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg, h₁, h₂⟩ := sparse_generators hm hd hsize
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ (box_injective hm hg)]
    simp
  · rw [box_sumset hm, card_image_of_injective _ hg]
    simp
  · intro ρ hρ t ℓ
    exact ⟨fun h => load_of_not_overloaded h₁ hρ t h,
      fun h => load_of_not_overloaded h₂ hρ t h⟩

example : @card_independent_tuples = @KonyObs.card_independent_tuples := rfl
example : exists_sparse_progression = KonyObs.exists_sparse_progression := rfl

/-- A subbox on the first `r` coordinates admits one common dilation with short
representatives for all its differences. -/
theorem exists_short_subset_of_box :
    ∀ m d p r : ℕ, 2 ≤ m → 1 ≤ r → r ≤ d → p.Prime → (m ^ d) ^ (4 * r) ≤ p →
      ∀ g : Fin d → ZMod p, Function.Injective (boxMap m g) →
        let A := univ.image (boxMap m g)
        let n := m ^ d
        ∃ S : Finset (ZMod p), S ⊆ A ∧ S.card = m ^ r ∧
          ∃ ρ : ZMod p, ρ ≠ 0 ∧ ∀ u ∈ S, ∀ v ∈ S,
            ∃ a : ℤ, (a : ZMod p) = ρ * (u - v) ∧ a.natAbs * n ^ 2 < p := by
  intro m d p r hm hr hrd hp hsize g hg
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hrd
  let n := m ^ (r + j)
  have hmn : m ≤ n := Nat.le_self_pow (by omega) m
  have hn : 1 < n := by omega
  have hQ : (n ^ 3) ^ r < p := by
    rw [← pow_mul]
    exact (Nat.pow_lt_pow_right hn (by omega : 3 * r < 4 * r)).trans_le hsize
  obtain ⟨ρ, hρ, c, hc⟩ := grid_short (fun i : Fin r => g (Fin.castAdd j i))
    (by positivity : 0 < n ^ 3) hQ
  let z : Fin j → Fin m := fun _ => ⟨0, by omega⟩
  let f (x : Fin r → Fin m) := boxMap m g (Fin.append x z)
  have hf : Function.Injective f := by
    intro x y h
    exact funext fun i => by simpa using congrFun (hg h) (Fin.castAdd j i)
  refine ⟨univ.image f, ?_, ?_, ρ, hρ, ?_⟩
  · intro u hu
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    exact mem_image_of_mem _ (mem_univ (Fin.append x z))
  · rw [card_image_of_injective _ hf]
    simp
  · intro u hu v hv
    obtain ⟨x, _, rfl⟩ := mem_image.mp hu
    obtain ⟨y, _, rfl⟩ := mem_image.mp hv
    refine ⟨_, ?_, short_differences (digit_bound hm hrd) c (fun i => (hc i).2) x y⟩
    unfold f
    rw [box_append, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, (hc i).1, mul_assoc]

example : exists_short_subset_of_box = KonyObs.exists_short_subset_of_box := rfl

end Proved

end KonyObs
