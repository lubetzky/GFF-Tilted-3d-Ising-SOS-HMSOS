-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeEnvelope
public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors

import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Relative envelopes on the parent tree at arbitrary arity -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Env

private theorem tsum_childProduct_le {V : Type*} [Fintype V] {Y : V → Type*}
    (B : (i : V) → Y i → ENNReal) (C : V → ENNReal) (hC : ∀ i, ∑' y, B i y ≤ C i) :
    (∑' y : (i : V) → Y i, ∏ i, B i (y i)) ≤ ∏ i, C i := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let box (i : V) := S.image (fun y => y i)
  have hbox : S ⊆ Fintype.piFinset box := by
    intro y hy
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem (fun y => y i) hy
  calc
    _ ≤ ∑ y ∈ Fintype.piFinset box, ∏ i, B i (y i) :=
      Finset.sum_le_sum_of_subset hbox
    _ = ∏ i, ∑ y ∈ box i, B i y := (Finset.prod_univ_sum box B).symm
    _ ≤ _ := Finset.prod_le_prod fun i _ => (ENNReal.sum_le_tsum _).trans (hC i)

/-- After bounding the complete Wick factor, integrate the selected
parent lines in independent displacements and use each child's relative
envelope at its actual anchor. The anchor maps may depend on all child
requests and all displacements. -/
theorem parentTree_of_pointwise {P X V : Type*} [AddCommGroup X] [Fintype V] {I : V → Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (child : (i : V) → P → I i → ENNReal) (cap : V → ENNReal)
    (hchild : ∀ i, Env (child i) (cap i))
    (line : ((i : V) → I i) → {i : V // i ≠ root} → X → ENNReal)
    (cost : {i : V // i ≠ root} → ENNReal)
    (hline : ∀ y i, (∑' d, line y i d) ≤ cost i)
    (anchorAt : P → ((i : V) → I i) → {x : V → X // x root = 0} → V → P)
    (out : P → (((i : V) → I i) × {x : V → X // x root = 0}) → ENNReal)
    (W : ENNReal)
    (hpoint : ∀ u y x, out u (y, x) ≤
      (W * ∏ i, child i (anchorAt u y x i) (y i)) *
        ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) :
    Env out ((W * ∏ i, cap i) * ∏ i, cost i) := by
  choose B hB hcap using hchild
  let L (y : (i : V) → I i) (x : {x : V → X // x root = 0}) :=
    ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  let E := renormalizedGraphAnchorEquiv (X := X) G hc root
  have hL (y : (i : V) → I i) : (∑' x, L y x) ≤ ∏ i, cost i := by
    rw [← E.tsum_eq]
    have hEq (d : {i : V // i ≠ root} → X) : L y (E d) = ∏ i, line y i (d i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (line y i) (congrFun (E.symm_apply_apply d) i)
    simp only [hEq]
    exact tsum_childProduct_le (line y) cost (hline y)
  refine ⟨fun p => (W * ∏ i, B i (p.1 i)) * L p.1 p.2, ?_, ?_⟩
  · rintro u ⟨y, x⟩
    exact (hpoint u y x).trans (mul_le_mul_left
      (mul_le_mul_right (Finset.prod_le_prod fun i _ => hB i _ _) W) _)
  · rw [ENNReal.tsum_prod (f := fun y x => (W * ∏ i, B i (y i)) * L y x)]
    simp_rw [ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hL y) _).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    exact mul_le_mul_left (mul_le_mul_right (tsum_childProduct_le B cap hcap) W) _

/-- A tag on the marked child or on any untouched sibling contributes
one factor of the required activity. Summation keeps this factor even
when it is zero. -/
theorem taggedParentTree_of_pointwise {P X V : Type*} [AddCommGroup X] [Fintype V]
    {I : V → Type*} (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (child tagged : (i : V) → P → I i → ENNReal) (cap tagCap : V → ENNReal) (q : ENNReal)
    (hchild : ∀ i, Env (child i) (cap i))
    (htag : ∀ i, Env (tagged i) (q * tagCap i))
    (line : ((i : V) → I i) → {i : V // i ≠ root} → X → ENNReal)
    (cost : {i : V // i ≠ root} → ENNReal)
    (hline : ∀ y i, (∑' d, line y i d) ≤ cost i)
    (anchorAt : P → ((i : V) → I i) → {x : V → X // x root = 0} → V → P)
    (out : P → (((i : V) → I i) × {x : V → X // x root = 0}) → ENNReal)
    (W : ENNReal)
    (hpoint : ∀ u y x, out u (y, x) ≤ ∑ k,
      (W * ∏ i, (if i = k then tagged i else child i) (anchorAt u y x i) (y i)) *
        ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) :
    Env out (q * ((W * ∑ k, tagCap k * ∏ i ∈ Finset.univ.erase k, cap i) * ∏ i, cost i)) := by
  let A (k i : V) := if i = k then tagged i else child i
  let C (k : V) := Function.update cap k (q * tagCap k)
  let L (y : (i : V) → I i) (x : {x : V → X // x root = 0}) :=
    ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  let row (k : V) (u : P) (p : ((i : V) → I i) × {x : V → X // x root = 0}) :=
    (W * ∏ i, A k i (anchorAt u p.1 p.2 i) (p.1 i)) * L p.1 p.2
  have hA (k i : V) : Env (A k i) (C k i) := by
    by_cases h : i = k
    · subst i
      simpa only [A, C, ite_eq_left rfl, Function.update_self] using htag k
    · simpa only [A, C, ite_eq_right h, Function.update_of_ne h] using hchild i
  have hEnv (k : V) : Env (row k) ((W * ∏ i, C k i) * ∏ i, cost i) :=
    parentTree_of_pointwise G hc root (A k) (C k) (hA k) line cost hline anchorAt (row k) W
      (fun _ _ _ => le_rfl)
  choose B hB hcap using hEnv
  refine ⟨fun p => ∑ k, B k p, ?_, ?_⟩
  · rintro u ⟨y, x⟩
    exact (hpoint u y x).trans (Finset.sum_le_sum fun k _ => hB k u (y, x))
  · rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine (Finset.sum_le_sum fun k _ => hcap k).trans_eq ?_
    have hC (k : V) : (∏ i, C k i) = q * (tagCap k * ∏ i ∈ Finset.univ.erase k, cap i) := by
      dsimp only [C]
      rw [Finset.prod_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase, mul_assoc]
    simp_rw [hC, ← Finset.sum_mul, ← Finset.mul_sum]
    ac_rfl

end TiltedIsing.Impl.RG.Packet3.Env
