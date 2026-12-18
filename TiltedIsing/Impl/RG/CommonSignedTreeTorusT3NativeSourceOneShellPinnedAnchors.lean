-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerPinnedRows

/-! # Absolute pinned-child profiles on the planar lift -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- Sum the parent lines against absolute pinned-child profiles on an additive
group. Every pinned child uses one pointwise line bound and every other
child uses one integrated line bound. -/
theorem sourcedGraphAnchor_tsum_le_of_pinnedProfiles
    {X V : Type*} [AddCommGroup X] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (pins : Finset {i : V // i ≠ root}) (t : X)
    (row : {i : V // i ≠ root} → X → ℝ) (P B : {i : V // i ≠ root} → ℝ)
    (hrow : ∀ i x, 0 ≤ row i x) (hPoint : ∀ i ∈ pins, ∀ x, row i x ≤ P i)
    (hSummable : ∀ i ∉ pins, Summable (row i))
    (hIntegrated : ∀ i ∉ pins, (∑' x, row i x) ≤ B i)
    (profile : pins → X → ℝ) (hprofile : ∀ i x, 0 ≤ profile i x)
    (hProfileSum : ∀ i, Summable (profile i)) :
    let Z := {x : V → X // x root = 0}
    let f (x : Z) := (∏ i : pins, profile i (x.val i.val.val + t)) *
      ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    Summable f ∧ (∑' x, f x) ≤
      (∏ i : pins, ∑' x, profile i x) *
        ((∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val) := by
  intro Z f
  let pos (x : Z) (i : pins) := x.val i.val.val + t
  let L (x : Z) := ∏ i, row i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  let K := (∏ i ∈ pins, P i) * ∏ i : {i : {i : V // i ≠ root} // i ∉ pins}, B i.val
  let mass (p : pins → X) := ∏ i, profile i (p i)
  have hK : 0 ≤ K := mul_nonneg
    (Finset.prod_nonneg fun i hi => (hrow i 0).trans (hPoint i hi 0))
    (Finset.prod_nonneg fun i _ => (tsum_nonneg (hrow i.val)).trans (hIntegrated i.val i.property))
  have hL (p : pins → X) :
      Summable (fun x : {x : Z // pos x = p} => L x.val) ∧
        (∑' x : {x : Z // pos x = p}, L x.val) ≤ K := by
    let e : {x : Z // pos x = p} ≃ {x : V → X //
        x root = 0 ∧ ∀ i : pins, x i.val.val = p i - t} :=
      { toFun := fun x => ⟨x.val.val, x.val.property, fun i =>
          eq_sub_of_add_eq (congrFun x.property i)⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, funext fun i =>
          eq_sub_iff_add_eq.mp (x.property.2 i)⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    let g (x : {x : V → X // x root = 0 ∧ ∀ i : pins, x i.val.val = p i - t}) :=
      L ⟨x.val, x.property.1⟩
    have h := sourceMerger_pinnedAnchorRows_sum_le_of_rowBounds G hc root pins
      (fun i => p i - t) row P B hrow hPoint hSummable hIntegrated
    change Summable g ∧ (∑' x, g x) ≤ K at h
    change Summable (g ∘ e) ∧ (∑' x, (g ∘ e) x) ≤ K
    refine ⟨(e.summable_iff (f := g)).mpr h.1, ?_⟩
    exact (e.tsum_eq g).le.trans h.2
  have hM := jetKernelOneStep_fintype_product_rows profile (fun i => ∑' x, profile i x)
    hprofile hProfileSum (fun _ => le_rfl)
  let e := Equiv.sigmaFiberEquiv pos
  let F (q : Σ p : pins → X, {x : Z // pos x = p}) := mass q.1 * L q.2.val
  have hF₀ (q) : 0 ≤ F q := mul_nonneg (Finset.prod_nonneg fun i _ => hprofile i _)
    (Finset.prod_nonneg fun i _ => hrow i _)
  have hFle (p : pins → X) : (∑' x : {x : Z // pos x = p}, F ⟨p, x⟩) ≤ K * mass p := by
    simp only [F, tsum_mul_left]
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hL p).2 (Finset.prod_nonneg fun i _ => hprofile i _)
  have hF : Summable F := (summable_sigma_of_nonneg hF₀).2
    ⟨fun p => (hL p).1.mul_left (mass p),
      (hM.1.mul_left K).of_nonneg_of_le (fun p => tsum_nonneg fun x => hF₀ ⟨p, x⟩) hFle⟩
  have hEq : f ∘ e = F := by
    funext q
    show mass (pos q.2.val) * L q.2.val = _
    rw [q.2.property]
  have hComp : Summable (f ∘ e) := by rw [hEq]; exact hF
  refine ⟨(e.summable_iff (f := f)).mp hComp, ?_⟩
  calc
    (∑' x, f x) = ∑' q, F q := by rw [← e.tsum_eq f, ← hEq]; rfl
    _ = ∑' p, ∑' x, F ⟨p, x⟩ := hF.tsum_sigma
    _ ≤ ∑' p, K * mass p := Summable.tsum_le_tsum hFle ((summable_sigma_of_nonneg hF₀).1 hF).2 (hM.1.mul_left K)
    _ ≤ _ := by
      rw [tsum_mul_left, mul_comm K]
      exact mul_le_mul_of_nonneg_right hM.2 hK

end TiltedIsing.Impl.RG
