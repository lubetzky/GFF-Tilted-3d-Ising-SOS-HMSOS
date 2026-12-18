-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerPinnedRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedGluing

/-! # Summing the absolute anchors of sourced children -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Integrate the absolute anchor profiles after using the point line
bound on their fibres. The product retains one point cost per prescribed
nonroot child, including when several children have the same anchor. -/
theorem sourcedGraphAnchor_sum_le_of_pinnedProfiles
    {X V : Type*} [AddCommGroup X] [Fintype X] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (pins : Finset {i : V // i ≠ root}) (t : X)
    (row : {i : V // i ≠ root} → X → ℝ) (P B : {i : V // i ≠ root} → ℝ)
    (hrow : ∀ i x, 0 ≤ row i x) (hPoint : ∀ i ∈ pins, ∀ x, row i x ≤ P i)
    (hIntegrated : ∀ i ∉ pins, (∑' x, row i x) ≤ B i)
    (profile : pins → X → ℝ) (hprofile : ∀ i x, 0 ≤ profile i x) :
    (∑ x : {x : V → X // x root = 0},
      (∏ i : pins, profile i (x.val i.val.val + t)) *
        ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) ≤
      (∏ i : pins, ∑ x, profile i x) *
        ((∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val) := by
  let Z := {x : V → X // x root = 0}
  let pos (x : Z) (i : pins) := x.val i.val.val + t
  let L (x : Z) := ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  let K := (∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val
  let mass (p : pins → X) := ∏ i, profile i (p i)
  have hL (p : pins → X) : (∑ x : {x : Z // pos x = p}, L x.val) ≤ K := by
    let e : {x : Z // pos x = p} ≃ {x : V → X //
        x root = 0 ∧ ∀ i : pins, x i.val.val = p i - t} :=
      { toFun := fun x => ⟨x.val.val, x.val.property, fun i =>
          eq_sub_of_add_eq (congrFun x.property i)⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, funext fun i =>
          (eq_sub_iff_add_eq.mp (x.property.2 i))⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    let f (x : {x : V → X // x root = 0 ∧ ∀ i : pins, x i.val.val = p i - t}) :=
      L ⟨x.val, x.property.1⟩
    have h := (sourceMerger_pinnedAnchorRows_sum_le_of_rowBounds G hc root pins
      (fun i => p i - t) row P B hrow hPoint (fun _ _ => Summable.of_finite) hIntegrated).2
    change (∑' x, f x) ≤ K at h
    rw [← e.tsum_eq f] at h
    change (∑' x : {x : Z // pos x = p}, L x.val) ≤ K at h
    exact (tsum_fintype (fun x : {x : Z // pos x = p} => L x.val)).ge.trans h
  let eqv := Equiv.sigmaFiberEquiv pos
  have hsplit :
      (∑ x : Z, mass (pos x) * L x) =
        ∑ p : pins → X, mass p * ∑ x : {x : Z // pos x = p}, L x.val := by
    rw [← eqv.sum_comp (fun x : Z => mass (pos x) * L x), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      change mass (pos x.val) * L x.val = mass p * L x.val
      rw [x.property]
  change (∑ x : Z, mass (pos x) * L x) ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ p : pins → X, mass p * K :=
      Finset.sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hL p)
        (Finset.prod_nonneg fun i _ => hprofile i (p i)))
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      unfold mass
      exact (Fintype.prod_sum profile).symm

end TiltedIsing.Impl.RG
