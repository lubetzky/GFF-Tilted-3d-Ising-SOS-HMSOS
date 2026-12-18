-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftQuotientAnchors
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum

/-! # Fold every anchor of the shifted spatial majorant -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem weighted_anchor_fiber_sum
    {Y X Q : Type*} [Fintype Q] (π : X → Q) (A : Y → X → ℝ) (hA : ∀ y t, 0 ≤ A y t)
    (hAs : ∀ y, Summable (A y)) (W : Y × Q → ℝ) (hW : ∀ u, 0 ≤ W u) :
    let massQ (u : Y × Q) := (∑' t : {t : X // π t = u.2}, A u.1 t.val) * W u
    let M (u : Y × X) := A u.1 u.2 * W (u.1, π u.2)
    Summable massQ → Summable M ∧ (∑' u, M u) = ∑' u, massQ u := by
  intro massQ M hQ
  have hM (u : Y × X) : 0 ≤ M u := mul_nonneg (hA _ _) (hW _)
  have hEach (y : Y) :
      Summable (fun t => M (y, t)) ∧ (∑' t, M (y, t)) = ∑' q, massQ (y, q) := by
    let f (u : Σ q, {t : X // π t = q}) := A y u.2.val * W (y, u.1)
    have hf (q : Q) : Summable (fun t : {t : X // π t = q} => f ⟨q, t⟩) :=
      ((hAs y).subtype _).mul_right (W (y, q))
    have hf₀ (u) : 0 ≤ f u := mul_nonneg (hA _ _) (hW _)
    have hsum : Summable f := (summable_sigma_of_nonneg hf₀).2 ⟨hf, Summable.of_finite⟩
    let e := Equiv.sigmaFiberEquiv π
    let g (t : X) := M (y, t)
    have he (u : Σ q, {t : X // π t = q}) : g (e u) = f u := by
      change A y u.2.val * W (y, π u.2.val) = A y u.2.val * W (y, u.1)
      rw [u.2.property]
    have hg : Summable (g ∘ e) := hsum.congr (fun u => (he u).symm)
    refine ⟨(e.summable_iff (f := g)).mp hg, ?_⟩
    calc
      _ = ∑' u, f u := (e.tsum_eq g).symm.trans (tsum_congr he)
      _ = ∑' q, ∑' t, f ⟨q, t⟩ := hsum.tsum_sigma
      _ = _ := tsum_congr fun q => by
        change (∑' t : {t : X // π t = q}, A y t.val * W (y, q)) =
          (∑' t : {t : X // π t = q}, A y t.val) * W (y, q)
        exact tsum_mul_right
  have hOuter : Summable (fun y => ∑' t, M (y, t)) :=
    hQ.prod.congr (fun y => (hEach y).2.symm)
  have hsum : Summable M := (summable_prod_of_nonneg hM).2 ⟨fun y => (hEach y).1, hOuter⟩
  exact ⟨hsum, hsum.tsum_prod.trans ((tsum_congr fun y => (hEach y).2).trans hQ.tsum_prod.symm)⟩

/-- Fold the absolute root anchor and the relative anchors of the other
children. The root keeps its planar profile until its own fibre sum.
The nonroot profiles already depend only on quotient anchors. -/
theorem sourcedGraphSpatialTsum_le_of_quotientProfiles
    {X Q V Y : Type*} [AddCommGroup X] [AddCommGroup Q] [Fintype Q] [Fintype V]
    (π : X →+ Q) (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (A : Y → X → ℝ) (hA : ∀ y t, 0 ≤ A y t) (hAs : ∀ y, Summable (A y))
    (profile : Y → {i : V // i ≠ root} → Q → ℝ)
    (hp : ∀ y i q, 0 ≤ profile y i q)
    (row : Y → {i : V // i ≠ root} → X → ℝ)
    (hrow : ∀ y i x, 0 ≤ row y i x) (hS : ∀ y i, Summable (row y i))
    (B : ℝ) :
    let ZX := {x : V → X // x root = 0}
    let ZQ := {x : V → Q // x root = 0}
    let line (y : Y) (i : {i : V // i ≠ root}) (u : Q) :=
      ∑' z : {z : X // π z = u}, row y i z.val
    let rest (y : Y) (q : Q) (x : ZQ) :=
      (∏ i, profile y i (x.val i.val + q)) *
        ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    let massQ (u : Y × Q) := (∑' t : {t : X // π t = u.2}, A u.1 t.val) * ∑ x : ZQ, rest u.1 u.2 x
    Summable massQ → (∑' u, massQ u) ≤ B →
    let mass (v : (Y × X) × ZX) := A v.1.1 v.1.2 *
      ((∏ i, profile v.1.1 i (π (v.2.val i.val) + π v.1.2)) *
        ∏ i, row v.1.1 i (v.2.val i.val - v.2.val (renormalizedAnchorParent G hc root i)))
    Summable mass ∧ (∑' v, mass v) ≤ B := by
  intro ZX ZQ line rest massQ hQ hQB mass
  let proj (u : Y × X) := (u.1, π u.2)
  let W (u : Y × Q) := ∑ x : ZQ, rest u.1 u.2 x
  have hW (u) : 0 ≤ W u := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hp _ i _)
      (Finset.prod_nonneg fun i _ => tsum_nonneg fun z => hrow _ i z.val)
  let M (u : Y × X) := A u.1 u.2 * W (proj u)
  obtain ⟨hMS, hME⟩ := weighted_anchor_fiber_sum π A hA hAs W hW hQ
  change Summable M at hMS
  change (∑' u, M u) = ∑' u, massQ u at hME
  have hF (u : Y × X) : Summable (fun x => mass (u, x)) ∧ (∑' x, mass (u, x)) ≤ M u := by
    have h := sourcedGraphAnchor_tsum_le_of_quotientProfiles π G hc root
      (fun x => ∏ i, profile u.1 i (x.val i.val + π u.2))
      (fun _ => Finset.prod_nonneg fun i _ => hp u.1 i _)
      (row u.1) (hrow u.1) (hS u.1)
    let f (x : ZX) :=
      (∏ i, profile u.1 i (π (x.val i.val) + π u.2)) *
        ∏ i, row u.1 i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
    change Summable f ∧ (∑' x, f x) ≤ W (proj u) at h
    change Summable (fun x => A u.1 u.2 * f x) ∧
      (∑' x, A u.1 u.2 * f x) ≤ A u.1 u.2 * W (proj u)
    exact ⟨h.1.mul_left _, tsum_mul_left.le.trans (mul_le_mul_of_nonneg_left h.2 (hA _ _))⟩
  have hMass₀ (v) : 0 ≤ mass v := mul_nonneg (hA _ _)
    (mul_nonneg (Finset.prod_nonneg fun i _ => hp _ i _)
      (Finset.prod_nonneg fun i _ => hrow _ i _))
  have hOuter : Summable (fun u => ∑' x, mass (u, x)) :=
    hMS.of_nonneg_of_le (fun u => tsum_nonneg fun x => hMass₀ (u, x)) (fun u => (hF u).2)
  have hs : Summable mass := (summable_prod_of_nonneg hMass₀).2 ⟨fun u => (hF u).1, hOuter⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  exact (hOuter.tsum_le_tsum (fun u => (hF u).2) hMS).trans (hME.le.trans hQB)

end TiltedIsing.Impl.RG
