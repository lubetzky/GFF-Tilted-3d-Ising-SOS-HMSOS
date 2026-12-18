-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Absolute order comparison from a signed short-history reindexing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Classical ENNReal

private theorem summable_norm_of_mass {ι : Type*} (a : ι → ℂ)
    (h : (∑' i, ENNReal.ofReal ‖a i‖) ≠ ⊤) : Summable (fun i => ‖a i‖) := by
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal h

private theorem ofReal_norm_tsum_le_mass {ι : Type*} (a : ι → ℂ) :
    ENNReal.ofReal ‖∑' i, a i‖ ≤ ∑' i, ENNReal.ofReal ‖a i‖ := by
  by_cases h : (∑' i, ENNReal.ofReal ‖a i‖) = ⊤
  · rw [h]
    exact le_top
  · have hs := summable_norm_of_mass a h
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (a i)) hs]
    exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)

private theorem ofReal_norm_add_le (a b : ℂ) :
    ENNReal.ofReal ‖a + b‖ ≤ ENNReal.ofReal ‖a‖ + ENNReal.ofReal ‖b‖ := by
  rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)

private theorem tsum_split_short {C : Type*} (f : C → ℂ) (s : C → Prop)
    (hf : Summable (fun i => ‖f i‖)) :
    (∑' i, f i) = (∑' i : {i // s i}, f i.val) + (∑' i, if s i then 0 else f i) := by
  classical
  let S : Set C := {i | s i}
  let left := S.indicator f
  let right := Sᶜ.indicator f
  have hleft : Summable left := Summable.of_norm_bounded hf (fun i => by
    by_cases hi : s i <;> simp [left, S, hi, norm_nonneg])
  have hright : Summable right := Summable.of_norm_bounded hf (fun i => by
    by_cases hi : s i <;> simp [right, S, hi, norm_nonneg])
  have hsum : f = fun i => left i + right i := by
    funext i
    by_cases hi : s i <;> simp [left, right, S, hi]
  calc
    (∑' i, f i) = (∑' i, left i) + (∑' i, right i) := by
      conv_lhs => rw [hsum]
      exact hleft.tsum_add hright
    _ = _ := by
      rw [show (∑' i, left i) = (∑' i : {i // s i}, f i.val) from (tsum_subtype S f).symm]
      congr 1
      apply tsum_congr
      intro i
      by_cases hi : s i
      · rw [ite_eq_left hi]
        exact Set.indicator_of_notMem (show i ∉ Sᶜ from fun h => h hi) _
      · rw [ite_eq_right hi]
        exact Set.indicator_of_mem (show i ∈ Sᶜ from hi) _

private theorem norm_uv_order_diff_le
    {A B : Type*} (a : A → ℂ) (b : B → ℂ)
    (p : A → Prop) (q : B → Prop)
    (e : {i // p i} ≃ {j // q j})
    (ha : (∑' i, ENNReal.ofReal ‖a i‖) ≠ ⊤)
    (hb : (∑' j, ENNReal.ofReal ‖b j‖) ≠ ⊤) :
    ENNReal.ofReal ‖(∑' i, a i) - (∑' j, b j)‖ ≤
      (∑' i : {i // p i}, ENNReal.ofReal ‖a i.val - b (e i).val‖) +
      (∑' i : A, if p i then 0 else ENNReal.ofReal ‖a i‖) +
      (∑' j : B, if q j then 0 else ENNReal.ofReal ‖b j‖) := by
  classical
  let x (i : {i // p i}) := a i.val
  let y (i : {i // p i}) := b (e i).val
  let ta (i : A) := if p i then 0 else a i
  let tb (j : B) := if q j then 0 else b j
  have hsa := summable_norm_of_mass a ha
  have hsb := summable_norm_of_mass b hb
  have hx : Summable x := hsa.of_norm.comp_injective Subtype.val_injective
  have hy : Summable y :=
    e.summable_iff.mpr (hsb.of_norm.comp_injective Subtype.val_injective)
  have hsplit : (∑' i, a i) - (∑' j, b j) =
      ((∑' i, (x i - y i)) + (∑' i, ta i)) - (∑' j, tb j) := by
    rw [tsum_split_short a p hsa, tsum_split_short b q hsb,
      ← e.tsum_eq (fun i : {j // q j} => b i.val), hx.tsum_sub hy]
    dsimp only [x, y, ta, tb]
    abel
  rw [hsplit, sub_eq_add_neg]
  refine (ofReal_norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ofReal_norm_add_le _ _).trans (add_le_add
      (ofReal_norm_tsum_le_mass _) ((ofReal_norm_tsum_le_mass ta).trans_eq (tsum_congr fun i => by
        by_cases hi : p i <;> simp [ta, hi])))
  · rw [norm_neg]
    exact (ofReal_norm_tsum_le_mass tb).trans_eq (tsum_congr fun j => by
      by_cases hj : q j <;> simp [tb, hj])

/-- On the original two ordered vacuum carriers, a signed equivalence
of the short parts bounds the difference of the orders by the joint
short change mass and the two separate tail masses. -/
theorem nativeUV_orderDifference_of_shortEquiv
    {A B : ℕ → Type*} (a : (k : ℕ) → A k → ℂ) (b : (k : ℕ) → B k → ℂ)
    (p : (k : ℕ) → A k → Prop) (q : (k : ℕ) → B k → Prop)
    (e : ∀ k, {i // p k i} ≃ {j // q k j})
    (ha : ∀ k, (∑' i, ENNReal.ofReal ‖a k i‖) ≠ ⊤)
    (hb : ∀ k, (∑' j, ENNReal.ofReal ‖b k j‖) ≠ ⊤)
    (M L R : ℝ) (hM : 0 ≤ M) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hShort : (∑' i : Σ k, {i // p k i}, ENNReal.ofReal ‖a i.1 i.2.val -
      b i.1 (e i.1 i.2).val‖) ≤ ENNReal.ofReal M)
    (hLeft : (∑' i : Σ k, A k, if p i.1 i.2 then 0 else ENNReal.ofReal ‖a i.1 i.2‖) ≤
      ENNReal.ofReal L)
    (hRight : (∑' j : Σ k, B k, if q j.1 j.2 then 0 else ENNReal.ofReal ‖b j.1 j.2‖) ≤
      ENNReal.ofReal R) :
    let d k := (∑' i, a k i) - (∑' j, b k j)
    Summable (fun k => ‖d k‖) ∧ (∑' k, ‖d k‖) ≤ M + L + R := by
  intro d
  rw [ENNReal.tsum_sigma'] at hShort hLeft hRight
  have hBound : (∑' k, ENNReal.ofReal ‖d k‖) ≤ ENNReal.ofReal (M + L + R) := by
    refine (ENNReal.tsum_le_tsum (fun k =>
      norm_uv_order_diff_le (a k) (b k) (p k) (q k) (e k) (ha k) (hb k))).trans ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.ofReal_add (add_nonneg hM hL) hR,
      ENNReal.ofReal_add hM hL]
    exact add_le_add (add_le_add hShort hLeft) hRight
  have hs := summable_norm_of_mass d (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBound)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs] at hBound
  exact ⟨hs, (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hM hL) hR)).mp hBound⟩

/-- A rooted order comparison lifts to the physical orders by
multiplying by the torus volume and adjoining the zero constant order. -/
theorem nativeUV_orderDifference_of_rootedOrders
    (order bulk : ℕ → ℂ) (V : ℕ) (d : ℕ → ℂ) (C : ℝ)
    (hzero : order 0 = 0) (hbulk₀ : bulk 0 = 0)
    (hsucc : ∀ k, order (k+1) - (V : ℂ) * bulk (k+1) = (V : ℂ) * d k)
    (hs : Summable (fun k => ‖d k‖)) (hC : (∑' k, ‖d k‖) ≤ C) :
    let diff k := ‖order k - (V : ℂ) * bulk k‖
    Summable diff ∧ (∑' k, diff k) ≤ (V : ℝ) * C := by
  intro diff
  have hSucc (k : ℕ) : diff (k+1) = (V : ℝ) * ‖d k‖ := by
    calc
      diff (k+1) = ‖(V : ℂ) * d k‖ := congrArg norm (hsucc k)
      _ = ‖(V : ℂ)‖ * ‖d k‖ := norm_mul _ _
      _ = _ := congrArg (· * ‖d k‖) (Complex.norm_natCast V)
  have hshift : Summable (fun k : ℕ => diff (k+1)) :=
    (hs.mul_left (V : ℝ)).congr (fun k => (hSucc k).symm)
  have ht : Summable diff := (summable_nat_add_iff 1).mp hshift
  have hDiff₀ : diff 0 = 0 := by
    simp only [diff, hzero, hbulk₀, mul_zero, sub_zero, norm_zero]
  refine ⟨ht, ?_⟩
  calc
    (∑' k, diff k) = diff 0 + (∑' k, diff (k+1)) := tsum_eq_zero_add' hshift
    _ = ∑' k, (V : ℝ) * ‖d k‖ := by
      rw [hDiff₀, zero_add]
      exact tsum_congr hSucc
    _ = (V : ℝ) * (∑' k, ‖d k‖) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)

end TiltedIsing.Impl.RG.Packet3
