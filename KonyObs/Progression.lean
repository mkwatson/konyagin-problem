/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import KonyObs.Intervals

/-! # A proper progression satisfying both interval estimates -/

@[expose] public section

noncomputable section
open Finset Real
open scoped Pointwise

namespace KonyObs

variable {p m d k : ℕ} [Fact p.Prime]

/-- Split each doubled digit at `m - 1` to realize every point as a sum. -/
lemma box_sumset (hm : 2 ≤ m) (g : Fin d → ZMod p) :
    univ.image (boxMap m g) + univ.image (boxMap m g) =
      univ.image (boxMap (2 * m - 1) g) := by
  have hadd (x y : Fin d → Fin m) (z : Fin d → Fin (2 * m - 1))
      (hz : ∀ i, (z i).val = (x i).val + (y i).val) :
      boxMap m g x + boxMap m g y = boxMap (2 * m - 1) g z := by
    unfold boxMap
    rw [← dotProduct_add]
    congr 1
    funext i
    simp [digitVector, hz]
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.mp ha
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp hc
    let z : Fin d → Fin (2 * m - 1) := fun i => ⟨(x i).val + (y i).val, by omega⟩
    exact mem_image.mpr ⟨z, mem_univ _, (hadd x y z (fun _ => rfl)).symm⟩
  · intro ha
    obtain ⟨z, _, rfl⟩ := mem_image.mp ha
    let x : Fin d → Fin m := fun i => ⟨min (z i).val (m - 1), by omega⟩
    let y : Fin d → Fin m := fun i => ⟨(z i).val - (m - 1), by omega⟩
    exact mem_add.mpr ⟨_, mem_image_of_mem _ (mem_univ x), _, mem_image_of_mem _ (mem_univ y),
      hadd x y z fun i => by dsimp [x, y]; omega⟩

omit [Fact p.Prime] in
/-- Restriction to the smaller box preserves injectivity. -/
lemma box_injective (hm : 2 ≤ m) {g : Fin d → ZMod p}
    (hg : Function.Injective (boxMap (2 * m - 1) g)) :
    Function.Injective (boxMap m g) := by
  let f (x : Fin d → Fin m) (i : Fin d) : Fin (2 * m - 1) := ⟨(x i).val, by omega⟩
  intro x y h
  have he : f x = f y := hg h
  exact funext fun i => Fin.ext (congrArg (@Fin.val (2 * m - 1)) (congrFun he i))

/-- The collision set has size strictly below half the space, leaving room to
exclude both families of overloaded generators. -/
lemma sparse_generators (hm : 2 ≤ m) (hd : 1 ≤ d) (hsize : (m ^ d) ^ 4 ≤ p) :
    let n := m ^ d
    let N := (2 * m - 1) ^ d
    ∃ g : Fin d → ZMod p, Function.Injective (boxMap (2 * m - 1) g) ∧
      g ∉ overloaded m d p n (3 * √(log m) * √(log p)) ∧
      g ∉ overloaded m d p N (3 * log m * log p / log ((N : ℝ) / n)) := by
  classical
  let n := m ^ d
  let N := (2 * m - 1) ^ d
  have hmn : m ≤ n := Nat.le_self_pow (by omega) m
  have hN : 2 * m - 1 ≤ N := Nat.le_self_pow (by omega) _
  have hnN : n < N := Nat.pow_lt_pow_left (by omega : m < 2 * m - 1) (by omega)
  have hNn : N < n ^ 2 := by
    unfold N n
    rw [← pow_mul, mul_comm d, pow_mul]
    apply Nat.pow_lt_pow_left _ (by omega)
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
  have hNp : N ^ 2 < p := by
    apply lt_of_lt_of_le _ hsize
    change N ^ 2 < n ^ 4
    simpa [← pow_mul] using Nat.pow_lt_pow_left hNn (by decide : 2 ≠ 0)
  have h2 : 2 * N ≤ p := by nlinarith
  have hm' : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hnN' : (n : ℝ) < N := by exact_mod_cast hnN
  have hn : (0 : ℝ) < n := by linarith
  have hX : 4 * log n ≤ log p := by
    have ht : (n : ℝ) ^ 4 ≤ p := by exact_mod_cast hsize
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) ht
  have hb : 0 < log ((N : ℝ) / n) := log_pos ((one_lt_div hn).mpr hnN')
  have hb' : log ((N : ℝ) / n) ≤ log n := by
    apply log_le_log (div_pos (hn.trans hnN') hn)
    rw [div_le_iff₀ hn, ← sq]
    exact_mod_cast hNn.le
  obtain ⟨hz, hz'⟩ := scale_parameters (log_pos hm')
    (show 4 * log m ≤ log p by linarith [log_le_log (by linarith) hmn']) hb (by linarith)
  let C := univ.filter fun g : Fin d → ZMod p => ¬Function.Injective (boxMap (2 * m - 1) g)
  let B := overloaded m d p n (3 * √(log m) * √(log p))
  let D := overloaded m d p N (3 * log m * log p / log ((N : ℝ) / n))
  have hc : 2 * C.card < p ^ d := card_collisions (by omega) hNp
  have hc₁ : 4 * B.card ≤ p ^ d := by
    apply card_overloaded hm (by omega) le_rfl (by change 2 * n ≤ p; omega)
    rw [show (m : ℝ) ^ d = n by simp [n], div_self hn.ne', log_one]
    exact hz
  have hc₂ : 4 * D.card ≤ p ^ d := by
    apply card_overloaded hm (by omega) hnN.le h2
    rw [show (m : ℝ) ^ d = n by simp [n]]
    exact hz'
  have hlt : #(C ∪ B ∪ D) < #(univ : Finset (Fin d → ZMod p)) := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have := card_union_le C B
    have := card_union_le (C ∪ B) D
    omega
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_union, not_or, C, mem_filter, mem_univ, true_and, not_not] at hg
  exact ⟨g, hg.1.1, hg.1.2, hg.2⟩

end KonyObs
