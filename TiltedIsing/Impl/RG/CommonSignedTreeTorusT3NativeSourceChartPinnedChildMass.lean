-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPinnedAnchors

/-! # Bulk and sourced child anchor profiles at one fixed relative placement -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- At a fixed relative placement, keep the absolute profiles of all
sourced children and use the uniform profile only at bulk children. The
root is already at its absolute anchor (t). -/
theorem sourcedGraphAnchor_sum_le_of_mixedProfiles
    {X V : Type*} [AddCommGroup X] [Fintype X] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (pins : Finset {i : V // i ≠ root}) (t : X)
    (row : {i : V // i ≠ root} → X → ℝ) (P B : {i : V // i ≠ root} → ℝ)
    (hrow : ∀ i x, 0 ≤ row i x) (hPoint : ∀ i ∈ pins, ∀ x, row i x ≤ P i)
    (hIntegrated : ∀ i ∉ pins, (∑' x, row i x) ≤ B i)
    (profile : V → X → ℝ) (bulk : {i : V // i ≠ root} → ℝ)
    (hprofile : ∀ i x, 0 ≤ profile i x)
    (hbulk : ∀ i ∉ pins, ∀ x, profile i.val x ≤ bulk i) :
    (∑ x : {x : V → X // x root = 0},
      (∏ i, profile i (x.val i + t)) *
        ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) ≤
      (profile root t * (∏ i ∈ pinsᶜ, bulk i)) *
        ((∏ i : pins, ∑ x, profile i.val.val x) *
        ((∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val)) := by
  let Z := {x : V → X // x root = 0}
  let L (x : Z) := ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  let v (x : Z) (i : V) := profile i (x.val i + t)
  let fixed (x : Z) := ∏ i : pins, v x i.val.val
  let F := profile root t * ∏ i ∈ pinsᶜ, bulk i
  have hF : 0 ≤ F := mul_nonneg (hprofile root t) (Finset.prod_nonneg fun i hi =>
    (hprofile i.val 0).trans (hbulk i (Finset.mem_compl.mp hi) 0))
  have hDom (x : Z) : (∏ i, v x i) ≤ F * fixed x := by
    have hRest : (∏ i : {i : V // i ≠ root}, v x i.val) =
        ∏ i ∈ Finset.univ.erase root, v x i :=
      (Finset.prod_subtype _ (fun i => by simp) (v x)).symm
    have hv : v x root = profile root t := by simp only [v, x.property, zero_add]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root), ← hRest, hv]
    let a (i : {i : V // i ≠ root}) := v x i.val
    change (∏ i, a i) * profile root t ≤ _
    rw [← Finset.prod_mul_prod_compl pins a, ← Finset.prod_coe_sort pins a]
    have hRestBound : (∏ i ∈ pinsᶜ, a i) ≤ ∏ i ∈ pinsᶜ, bulk i :=
      Finset.prod_le_prod₀ (fun i _ => hprofile i.val _) (fun i hi =>
        hbulk i (Finset.mem_compl.mp hi) _)
    have hFix : 0 ≤ fixed x := Finset.prod_nonneg fun i _ => hprofile i.val.val _
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRestBound hFix)
      (hprofile root t)
    change (fixed x * (∏ i ∈ pinsᶜ, a i)) * profile root t ≤
      (profile root t * ∏ i ∈ pinsᶜ, bulk i) * fixed x
    calc
      _ ≤ (fixed x * ∏ i ∈ pinsᶜ, bulk i) * profile root t := h
      _ = _ := by ring
  change (∑ x : Z, (∏ i, v x i) * L x) ≤ _
  calc
    _ ≤ ∑ x : Z, (F * fixed x) * L x :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hDom x)
        (Finset.prod_nonneg fun i _ => hrow i _)
    _ = F * ∑ x : Z, fixed x * L x := by simp only [mul_assoc, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sourcedGraphAnchor_sum_le_of_pinnedProfiles G hc root pins t row P B hrow hPoint
        hIntegrated (fun i => profile i.val.val) (fun i => hprofile i.val.val)) hF

end TiltedIsing.Impl.RG
