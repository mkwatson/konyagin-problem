/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Statement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Sigma

/-! # Independent tuples in a digit box -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {p m d k : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Reducing a digit loses no information, even for a full alphabet of size `p`. -/
lemma digitVector_injective (hmp : m ≤ p) :
    Function.Injective (digitVector (m := m) (d := d) p) := by
  intro x y h
  funext i
  apply Fin.ext
  simpa only [digitVector, ZMod.val_natCast_of_lt ((x i).isLt.trans_le hmp),
    ZMod.val_natCast_of_lt ((y i).isLt.trans_le hmp)] using congrArg ZMod.val (congrFun h i)

open Classical in
/-- Coordinates indexed by a basis of the column space separate the row space. -/
lemma card_in_span (hm : 2 ≤ m) (hmp : m ≤ p)
    (U : Finset (Fin d → Fin m)) (v : Fin k → Fin d → ZMod p) :
    #{x : U | digitVector p x.val ∈ Submodule.span (ZMod p) (Set.range v)} ≤ m ^ k := by
  let A : Matrix (Fin k) (Fin d) (ZMod p) := Matrix.of v
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' (ZMod p) A.col
  let : Fintype ι := Fintype.ofInjective a ha
  have hι : Fintype.card ι ≤ k := by simpa using hi.fintype_card_le_finrank
  have hb : #(univ : Finset (ι → Fin m)) ≤ m ^ k := by
    simpa [Fintype.card_fun] using Nat.pow_le_pow_right (by omega : 0 < m) hι
  refine le_trans (card_le_card_of_injOn (fun x : U => x.val ∘ a)
    (fun _ _ => mem_univ _) ?_) hb
  intro x hx y hy h
  have hr : LinearMap.range A.vecMulLinear = Submodule.span (ZMod p) (Set.range v) :=
    range_vecMulLinear A
  obtain ⟨u, hu⟩ := show digitVector p x.val ∈ LinearMap.range A.vecMulLinear from
    hr.symm ▸ (mem_filter.mp hx).2
  obtain ⟨w, hw⟩ := show digitVector p y.val ∈ LinearMap.range A.vecMulLinear from
    hr.symm ▸ (mem_filter.mp hy).2
  apply Subtype.ext
  apply digitVector_injective hmp
  rw [← hu, ← hw]
  have he : Set.EqOn (dotProductEquiv (ZMod p) (Fin k) u)
      (dotProductEquiv (ZMod p) (Fin k) w) (Set.range (A.col ∘ a)) := by
    rintro _ ⟨i, rfl⟩
    change A.vecMulLinear u (a i) = A.vecMulLinear w (a i)
    rw [hu, hw]
    exact congrArg (fun b : Fin m => (b.val : ZMod p)) (congrFun h i)
  funext i
  apply LinearMap.eqOn_span he (x := A.col i)
  rw [hs]
  exact Submodule.subset_span (Set.mem_range_self i)

open Classical in
/-- Ordered selections from `U` whose reductions are linearly independent. -/
def tuples (p k : ℕ) [Fact p.Prime] (U : Finset (Fin d → Fin m)) :=
  univ.filter fun x : Fin k → U => LinearIndependent (ZMod p) (fun i => digitVector p (x i).val)

/-- Prepending a point outside the span preserves independence. At least half
of the points are available for every independent tail. -/
lemma card_extensions (hm : 2 ≤ m) (hmp : m ≤ p)
    (U : Finset (Fin d → Fin m)) (hU : 2 * m ^ k ≤ U.card) :
    U.card * (tuples p k U).card ≤ 2 * (tuples p (k + 1) U).card := by
  classical
  let choices (x : Fin k → U) := univ.filter fun y : U =>
    digitVector p y.val ∉ Submodule.span (ZMod p) (Set.range fun i => digitVector p (x i).val)
  have hn (x : Fin k → U) : U.card ≤ 2 * (choices x).card := by
    let v := fun i => digitVector p (x i).val
    have he : #{y : U | digitVector p y.val ∈ Submodule.span (ZMod p) (Set.range v)}
        + (choices x).card = U.card := by
      rw [← Fintype.card_coe U, ← card_univ]
      exact card_filter_add_card_filter_not _
    have := card_in_span hm hmp U v
    omega
  have hc : #((tuples p k U).sigma choices) ≤ (tuples p (k + 1) U).card := by
    refine card_le_card_of_injOn (fun z => Fin.cons (α := fun _ => U) z.2 z.1) ?_ ?_
    · rintro ⟨x, y⟩ hz
      obtain ⟨hx, hy⟩ := mem_sigma.mp hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he : (fun i => digitVector p ((Fin.cons (α := fun _ => U) y x) i).val) =
          Fin.cons (α := fun _ => Fin d → ZMod p) (digitVector p y.val)
            (fun i => digitVector p (x i).val) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [he, linearIndependent_finCons]
      exact ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp h
      rfl
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hc)
  rw [card_sigma, mul_sum, mul_comm U.card, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => hn x

/-- Iterate the extension estimate, starting with the unique empty tuple. -/
lemma tuples_lower (hm : 2 ≤ m) (hmp : m ≤ p)
    (U : Finset (Fin d → Fin m)) (hU : ∀ j < k, 2 * m ^ j ≤ U.card) :
    U.card ^ k ≤ 2 ^ k * (tuples p k U).card := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    exact card_pos.mpr ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, linearIndependent_empty_type⟩⟩
  | succ k ih =>
    calc
      U.card ^ (k + 1) = U.card * U.card ^ k := pow_succ' _ _
      _ ≤ U.card * (2 ^ k * (tuples p k U).card) :=
        Nat.mul_le_mul_left _ (ih fun j hj => hU j (by omega))
      _ = 2 ^ k * (U.card * (tuples p k U).card) := mul_left_comm _ _ _
      _ ≤ 2 ^ k * (2 * (tuples p (k + 1) U).card) :=
        Nat.mul_le_mul_left _ (card_extensions hm hmp U (hU k (by omega)))
      _ = _ := by rw [pow_succ, mul_assoc]

end KonyObs
