/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Counting
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Large intersections at one interval -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {p m d k : ℕ} [Fact p.Prime]

/-- Inputs landing in `I` after dilation. Distinct inputs may still have the same output. -/
def hits (m : ℕ) (g : Fin d → ZMod p) (ρ : ZMod p) (I : Finset (ZMod p)) :=
  univ.filter fun x => ρ * boxMap m g x ∈ I

open Classical in
/-- All independent tuples in the full box. -/
def rows (p m d k : ℕ) [Fact p.Prime] :=
  univ.filter fun x : Fin k → Fin d → Fin m => LinearIndependent (ZMod p) (digitVector p ∘ x)

/-- Forgetting the membership proofs embeds the independent tuples of hits into
the independent tuples of the whole box landing in the interval. -/
lemma tuples_hits (g : Fin d → ZMod p) (ρ : ZMod p) (I : Finset (ZMod p)) :
    (tuples p k (hits m g ρ I)).card ≤
      #{x ∈ rows p m d k | ∀ i, ρ * boxMap m g (x i) ∈ I} := by
  classical
  refine card_le_card_of_injOn (fun x i => (x i).val) ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩,
      fun i => (mem_filter.mp (x i).property).2⟩
  · exact fun _ _ _ _ h => funext fun i => Subtype.ext (congrFun h i)

/-- At a prescribed multiplier and interval, at most a fraction `1 / (4 * p ^ 2)`
of the generators exceed the threshold. Count independent tuples on both sides. -/
lemma card_large_load (hm : 2 ≤ m) (hmp : m ≤ p)
    (ρ : ZMod p) (hρ : ρ ≠ 0) (I : Finset (ZMod p)) {F : ℝ}
    (hF : 2 * (m : ℝ) ^ (k - 1) ≤ F)
    (hscale : 4 * (p : ℝ) ^ 2 * (2 * (m : ℝ) ^ d * I.card) ^ k ≤ (F * p) ^ k) :
    4 * p ^ 2 * #{g : Fin d → ZMod p | F < ((hits m g ρ I).card : ℝ)} ≤ p ^ d := by
  classical
  let s := univ.filter fun g : Fin d → ZMod p => F < ((hits m g ρ I).card : ℝ)
  let P (g : Fin d → ZMod p) (x : Fin k → Fin d → Fin m) :=
    ∀ i, ρ * boxMap m g (x i) ∈ I
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpos : 0 < F := lt_of_lt_of_le (by positivity) hF
  have hl (g) (hg : g ∈ s) : F ^ k ≤ (2 : ℝ) ^ k * #{x ∈ rows p m d k | P g x} := by
    let U := hits m g ρ I
    have hU : F ≤ (U.card : ℝ) := (mem_filter.mp hg).2.le
    have hcut : 2 * m ^ (k - 1) ≤ U.card := by exact_mod_cast hF.trans hU
    have h := tuples_lower (k := k) hm hmp U fun j hj =>
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega : j ≤ k - 1))).trans hcut
    refine (pow_le_pow_left₀ hpos.le hU k).trans ?_
    exact_mod_cast h.trans (Nat.mul_le_mul_left _ (tuples_hits (k := k) (m := m) g ρ I))
  have hu (x) (hx : x ∈ rows p m d k) : #{g | P g x} * p ^ k ≤ p ^ d * I.card ^ k :=
    tuple_mass x (mem_filter.mp hx).2 ρ hρ I
  have hr : (rows p m d k).card ≤ (m ^ d) ^ k := by
    simpa [Fintype.card_fun] using card_le_univ (rows p m d k)
  have hb := card_many s (rows p m d k) P (by positivity) hl hu
  push_cast at hb
  have hreal : 4 * (p : ℝ) ^ 2 * s.card ≤ (p : ℝ) ^ d := by
    apply le_of_mul_le_mul_right _ (show 0 < (F * p) ^ k by positivity)
    calc
      _ = 4 * (p : ℝ) ^ 2 * (s.card * F ^ k * p ^ k) := by ring
      _ ≤ 4 * (p : ℝ) ^ 2 * (2 ^ k * ((m ^ d : ℝ) ^ k * (p ^ d * I.card ^ k))) := by
        apply mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
        gcongr
        exact_mod_cast hr
      _ = (p : ℝ) ^ d * (4 * p ^ 2 * (2 * (m : ℝ) ^ d * I.card) ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
  exact_mod_cast hreal

end KonyObs
