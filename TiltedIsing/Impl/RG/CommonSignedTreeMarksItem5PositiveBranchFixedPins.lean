-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates

import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Summing the selected tree with every source-child anchor fixed -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_unpinnedDisplacements_injective
    {V X : Type*} [AddCommGroup X] (G : SimpleGraph V) (hc : G.Connected)
    (root : V) (pins : Set V) (hroot : root ∈ pins) (fixed : V → X) :
    Function.Injective (fun (x : {x : V → X // ∀ v ∈ pins, x v = fixed v})
      (i : {i : {v : V // v ≠ root} // i.val ∉ pins}) =>
        x.val i.val.val - x.val (renormalizedAnchorParent G hc root i.val)) := by
  intro x y he
  apply Subtype.ext
  funext v
  induction hd : G.dist v root using Nat.strong_induction_on generalizing v with
  | h d ih =>
    by_cases hv : v ∈ pins
    · exact (x.property v hv).trans (y.property v hv).symm
    have hne : v ≠ root := fun h => hv (h ▸ hroot)
    let i : {v : V // v ≠ root} := ⟨v, hne⟩
    have hp : G.dist (renormalizedAnchorParent G hc root i) root < d :=
      (renormalizedAnchorParent_decreases G hc root i).trans_eq hd
    have hx := congrFun he ⟨i, hv⟩
    change x.val v - x.val (renormalizedAnchorParent G hc root i) =
      y.val v - y.val (renormalizedAnchorParent G hc root i) at hx
    rw [ih _ hp _ rfl] at hx
    exact sub_left_injective hx

/-- On the actual BBF spanning tree, a fixed non-root source-child
anchor allows its parent line to be estimated pointwise. The displacement
variables on the other edges determine all unfixed anchors. Each
parent line is identified by `jetKernelOneStepParentLineIndex` in
the original Wick history. The pointwise and integrated row bounds
must apply with any spatial weights included in `row`. -/
theorem item5_fixedSourceAnchors_parentRows_le_of_bounds
    {r : ℕ} {X : Type*} [AddCommGroup X]
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (pins : Set (Fin (r + 1))) (hroot : root ∈ pins)
    (fixed : Fin (r + 1) → X)
    (row : Fin S.toList.length → X → ℝ)
    (point total : Fin S.toList.length → ℝ)
    (hrow : ∀ k z, 0 ≤ row k z) (hpoint₀ : ∀ k, 0 ≤ point k)
    (hpoint : ∀ (v : {v : Fin (r + 1) // v ≠ root}), v.val ∈ pins → ∀ z,
      row (jetKernelOneStepParentLineIndex S hS root v) z ≤
        point (jetKernelOneStepParentLineIndex S hS root v))
    (htotal : ∀ (v : {v : Fin (r + 1) // v ≠ root}), v.val ∉ pins →
      let k := jetKernelOneStepParentLineIndex S hS root v
      Summable (row k) ∧ (∑' z, row k z) ≤ total k) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e : ForestPair (Fin (r + 1)) => e.val.2) S
    let hc := (wickSpanningTrees_isTree hS).connected
    let k := jetKernelOneStepParentLineIndex S hS root
    let f (x : {x : Fin (r + 1) → X // ∀ v ∈ pins, x v = fixed v}) :=
      ∏ v : {v : Fin (r + 1) // v ≠ root},
        row (k v) (x.val v.val - x.val (renormalizedAnchorParent G hc root v))
    Summable f ∧ (∑' x, f x) ≤
      (∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∈ pins}, point (k v.val)) *
        ∏ v : {v : {v : Fin (r + 1) // v ≠ root} // v.val ∉ pins}, total (k v.val) := by
  intro G hc k f
  let I := {v : Fin (r + 1) // v ≠ root}
  let P := {v : I // v.val ∈ pins}
  let U := {v : I // v.val ∉ pins}
  let A := {x : Fin (r + 1) → X // ∀ v ∈ pins, x v = fixed v}
  let displacement (x : A) (v : I) := x.val v.val - x.val (renormalizedAnchorParent G hc root v)
  let d (x : A) (v : U) := displacement x v.val
  have hd : Function.Injective d := item5_unpinnedDisplacements_injective G hc root pins hroot fixed
  let p := ∏ v : P, point (k v.val)
  have hp : 0 ≤ p := Finset.prod_nonneg (fun v _ => hpoint₀ _)
  let R (v : U) := row (k v.val)
  obtain ⟨hR, hsum⟩ := jetKernelOneStep_fintype_product_rows R (fun v => total (k v.val))
    (fun v z => hrow _ _) (fun v => (htotal v.val v.property).1)
    (fun v => (htotal v.val v.property).2)
  let F (z : U → X) := p * ∏ v, R v (z v)
  have hF : Summable F := hR.mul_left p
  have hF₀ (z : U → X) : 0 ≤ F z :=
    mul_nonneg hp (Finset.prod_nonneg (fun v _ => hrow _ _))
  have hf (x : A) : 0 ≤ f x := Finset.prod_nonneg (fun v _ => hrow _ _)
  have hle (x : A) : f x ≤ F (d x) := by
    let w (v : I) := row (k v) (displacement x v)
    change (∏ v : I, w v) ≤ p * ∏ v : U, w v.val
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : I => v.val ∈ pins) w]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun v _ => hrow _ _) (fun v _ => hpoint v.val v.property _))
      (Finset.prod_nonneg (fun v _ => hrow _ _))
  have hconv := (hF.comp_injective hd).of_nonneg_of_le hf hle
  refine ⟨hconv, ?_⟩
  calc
    _ ≤ ∑' z, F z := hconv.tsum_le_tsum_of_inj d hd (fun z _ => hF₀ z) hle hF
    _ = p * ∑' z : U → X, ∏ v, R v (z v) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hp

end TiltedIsing.Impl.RG.Packet3
