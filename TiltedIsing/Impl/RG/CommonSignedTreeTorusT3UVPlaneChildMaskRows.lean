-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneChildAddressSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMassNotKept
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalLiftChart
import Mathlib.Tactic

/-! # The window-restricted masked children as sums of the window-restricted original rows

For positions in a finite window `V` all of whose points `t` satisfy `-t = firstTreeWindowSite
sites d q` for some `q < d`, every word of legs inside `V` has its output endpoints in the output
window `firstTreeWindowSupport sites d` (`uvPlane_windowSupport_of_mem`). Hence the window-support
hypothesis of `physicalT3_compensatedWindowMask_eq_sum_addresses` holds on `V`, and the masked child
restricted to `V` is the sum over the addresses of order `z` with all patterns in `Zs` of the
window-restricted original rows `uvPlaneOriginalRow` of the inverse chart `uvPlaneChartInv sites`
(`uvPlane_childMask_eq_sum_originalRow`). The two hypotheses `hKa` and `hKb` of
`uvPlaneDatum_diffMass_le_of_notKept` follow for the masks `uvPlanarFitsIn Zs` and
`uvPlanarFitsIn Zall` (`uvPlane_hKa_of_window`, `uvPlane_hKb_of_window`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

attribute [local instance] nativeUVPlanarOuterImagesOrder

/-- Legs in a window `V` of sites of the output window have their endpoints in the output window. -/
theorem uvPlane_windowSupport_of_mem (sites : ℕ ≃ HexCoord) (d : ℕ) (V : Finset Pt)
    (hV : ∀ t ∈ V, ∃ q : Fin d, firstTreeWindowSite sites d q = -t) {m : ℕ}
    (α : Fin m → JetLeg) (w : Fin m → Pt) (hw : ∀ t, w t ∈ V) :
    Finset.univ.image (initialEndpoint_originalTuple (fun j => (α j).1) (fun j => -w j)) ⊆
      firstTreeWindowSupport sites d := by
  intro o ho
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ho
  obtain ⟨q, hq⟩ := hV (w j) (hw j)
  have hc : initialEndpoint_originalColor (α j).1 = 0 ∨ initialEndpoint_originalColor (α j).1 = 1 := by
    unfold initialEndpoint_originalColor
    have h2 : (α j).1.val % 2 = 0 ∨ (α j).1.val % 2 = 1 := by omega
    rcases h2 with h2 | h2
    · left; exact Fin.ext (by simpa using h2)
    · right; exact Fin.ext (by simpa using h2)
  unfold firstTreeWindowSupport
  rw [Finset.mem_image]
  have hqd : q.val < d := q.isLt
  rcases hc with hc | hc
  · refine ⟨⟨q.val, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only [firstTreeWindowOutput, dite_eq_left hqd, initialEndpoint_originalTuple, hc]
    exact Prod.ext rfl (by simpa [firstTreeWindowSite] using hq)
  · refine ⟨⟨d + q.val, by omega⟩, Finset.mem_univ _, ?_⟩
    have hnot : ¬ d + q.val < d := by omega
    simp only [firstTreeWindowOutput, dite_eq_right hnot, initialEndpoint_originalTuple, hc,
      Nat.add_sub_cancel_left]
    exact Prod.ext rfl (by simpa [firstTreeWindowSite] using hq)

/-- **The window-restricted masked child of order `z` as a sum of window-restricted original rows.** -/
theorem uvPlane_childMask_eq_sum_originalRow
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
    (Zs Zall : Finset TorusFirstTreesPlanarInput) (hsub : Zs ⊆ Zall)
    (hZ : ∀ a ∈ Zs, a.support ⊆ patch) (O : Finset ℕ) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d, firstTreeWindowSite sites d q = -t)
    (z : ℕ) (hO : ∀ z', z = z' + 1 → z' ∈ O) (m : ℕ) (hm : 2 ≤ m)
    (α : Fin m → JetLeg) (w : Fin m → Pt) :
    (if ∀ t, w t ∈ V then
        physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs) z m α w
      else 0) =
      ∑ h : UVPlaneFastRawAddress Zall O d,
        if uvPlaneFastAddressOrder h = z ∧ uvPlaneFastAddressInPatterns Zs h then
          uvPlaneOriginalRow D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
            ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites)
            (Real.sqrt P.C.scale : ℂ) Zall O (P.O i y).shell.p y.val
            (P.O i y).shell.dStar.val V h m α w
        else 0 := by
  classical
  by_cases hw : ∀ t, w t ∈ V
  · rw [ite_eq_left hw]
    have h0 := physicalT3_compensatedWindowMask_eq_sum_addresses Q P i y e sites patch Zs Zall
      hsub hZ O loc x hsite z hO m α w hm (uvPlane_windowSupport_of_mem sites d V hV α w hw)
    simp only at h0
    rw [h0]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs with hh
    · simp only [uvPlaneOriginalRow]
      rw [ite_eq_left hw, uvPlaneSupportSites_uvPlaneChartInv, uvUnaryPlaneWindowEmit_chartInv_eq,
        ← vacuumPlanarWindowAmplitude_zero_eq_allocated D β ξ (P.K i).weights e]
    · rfl
  · rw [ite_eq_right hw]
    refine (Finset.sum_eq_zero fun h _ => ?_).symm
    split_ifs
    · simp only [uvPlaneOriginalRow]
      rw [ite_eq_right hw]
    · rfl

/-- Every address over `Zall` has all its patterns in `Zall`. -/
theorem uvPlaneFastAddressInPatterns_self {Zall : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    {d : ℕ} (h : UVPlaneFastRawAddress Zall O d) : uvPlaneFastAddressInPatterns Zall h := by
  rcases h with u | ⟨k, I, P, h⟩
  · trivial
  · exact fun i => (P i).property

/-- The order of an address over the orders `range k` is at most `k`. -/
theorem uvPlaneFastAddressOrder_le_of_range {Zall : Finset TorusFirstTreesPlanarInput} {k d : ℕ}
    (h : UVPlaneFastRawAddress Zall (Finset.range k) d) : uvPlaneFastAddressOrder h ≤ k := by
  rcases h with u | ⟨k', I, P, h⟩
  · exact Nat.zero_le _
  · exact Nat.succ_le_of_lt (Finset.mem_range.mp k'.property)

/-- **`hKa` of `uvPlaneDatum_diffMass_le_of_notKept` for the masked children of the mask
`uvPlanarFitsIn Zs`.** -/
theorem uvPlane_hKa_of_window
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
    (Zs Zall : Finset TorusFirstTreesPlanarInput) (hsub : Zs ⊆ Zall)
    (hZ : ∀ a ∈ Zs, a.support ⊆ patch) (k : ℕ) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d, firstTreeWindowSite sites d q = -t) :
    ∀ z ≤ k, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (w : Fin m → Pt),
      (if ∀ t, w t ∈ V then
          physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zs) z m α w
        else 0) =
        ∑ h : UVPlaneFastRawAddress Zall (Finset.range k) d,
          if uvPlaneFastAddressOrder h = z ∧ uvPlaneFastAddressInPatterns Zs h then
            uvPlaneOriginalRow D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
              ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites)
              (Real.sqrt P.C.scale : ℂ) Zall (Finset.range k) (P.O i y).shell.p y.val
              (P.O i y).shell.dStar.val V h m α w
          else 0 := by
  intro z hz m hm α w
  refine uvPlane_childMask_eq_sum_originalRow Q P i y e sites patch Zs Zall hsub hZ _ loc x hsite V hV
    z (fun z' hz' => ?_) m hm α w
  rw [Finset.mem_range]
  omega

/-- **`hKb` of `uvPlaneDatum_diffMass_le_of_notKept` for the masked children of the mask
`uvPlanarFitsIn Zall`.** -/
theorem uvPlane_hKb_of_window
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex)
    (Zall : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Zall, a.support ⊆ patch) (k : ℕ) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) (hV : ∀ t ∈ V, ∃ q : Fin d, firstTreeWindowSite sites d q = -t) :
    ∀ z ≤ k, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (w : Fin m → Pt),
      (if ∀ t, w t ∈ V then
          physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites (uvPlanarFitsIn Zall) z m α w
        else 0) =
        ∑ h : UVPlaneFastRawAddress Zall (Finset.range k) d,
          if uvPlaneFastAddressOrder h = z then
            uvPlaneOriginalRow D β ξ (P.K i).weights ((P.K i).covariance.kernel y)
              ((P.K i).externalKernel y) x loc (uvPlaneChartInv sites)
              (Real.sqrt P.C.scale : ℂ) Zall (Finset.range k) (P.O i y).shell.p y.val
              (P.O i y).shell.dStar.val V h m α w
          else 0 := by
  intro z hz m hm α w
  rw [uvPlane_hKa_of_window Q P i y e sites patch Zall Zall (Finset.Subset.refl _) hZ k loc x hsite
    V hV z hz m hm α w]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hg := uvPlaneFastAddressInPatterns_self h
  by_cases hc : uvPlaneFastAddressOrder h = z <;> simp [hc, hg]

end TiltedIsing.Impl.RG.Packet3
