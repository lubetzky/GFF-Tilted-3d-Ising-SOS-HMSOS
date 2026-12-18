-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Readout of the incident signed UV chart rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvChartPolynomial_degree_ge_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d n cap : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hn : cap ≤ n) (ψ : JetLeg → ((ℤ × ℤ) ⧸ Γ) → GeneratorSpace d)
    (R : (Fin (n+2) → JetLeg) → (Fin (n+2) → ((ℤ × ℤ) ⧸ Γ)) → ℂ) :
    sourcedJetChartPolynomial Γ e κ ρ s cap ψ (sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n R) = 0 := by
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_eq_zero
  intro i _
  have hi : n ≠ i.val := by omega
  simp [sourcedJetChartOfDegree_decode, sourcedJetRowsOfDegree, hi]

/-- Each signed chart row reads as the sum over its original Fourier
assignments. Exterior degrees beyond the readout cap vanish by dimension. -/
theorem physicalT3_uvSmoothChartRow_projected
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {E : Finset CoefficientRgEdge} {m q : ℕ} (w : Fin (m+1) → E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (i : PhysicalT3UVChartFibre T w)
    (I : Fin q ↪ Fin G.modes)
    (hSupport : ∀ j, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I j)) ≠ 0) :
    let D := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let ψ (a : JetLeg) (x : HexCoord ⧸ Γ[T]) := physicalT3SiteGenerator G D (a,x)
    let h := i.2.2.2
    project (sourcedJetChartPolynomial Γ[T] e κ ρ s (2 * G.modes) ψ
      (physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs i)) =
      if 2 ≤ h.degree then project (∑ u : Fin h.degree → Fin (2 * G.modes),
        physicalT3OuterAllocatedAmplitude F β ξ hT cut G.twist C w L (h.assign u) i.2.1 •
          physicalT3OuterEmittedWord (h.assign u)) else 0 := by
  intro D C L project e ψ h
  unfold physicalT3_uvSmoothChartRow
  dsimp only
  by_cases hd : 2 ≤ h.degree
  · rw [dif_pos hd, if_pos hd]
    by_cases hc : h.degree - 2 < 2 * G.modes
    · let H := h.assign (n := G.modes) (fun _ => ⟨0, by omega⟩)
      have hn : h.degree - 2 + 2 = physicalT3OuterEmittedDegree H := Nat.sub_add_cancel hd
      exact (physicalT3_uvAllocatedHistory_projected_chart F β ξ hT G S O cut r o ho
        w H i.2.1 hn hc e κ ρ s hρ hs I hSupport).1
    · have hword (u : Fin h.degree → Fin (2 * G.modes)) :
          physicalT3OuterEmittedWord (h.assign u) = 0 := by
        apply (monomialBasis G.modes).ext_elem
        intro U
        rw [map_zero]
        exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by
          have hu := Finset.card_le_univ U
          rw [Fintype.card_fin] at hu
          change U.card ≠ h.degree
          omega)
      simp only [hword, smul_zero, Finset.sum_const_zero, map_zero]
      unfold physicalT3_uvAllocatedSmoothChart
      exact (congrArg project (uvChartPolynomial_degree_ge_eq_zero Γ[T] e κ ρ s hρ hs
        (Nat.le_of_not_gt hc) ψ _)).trans (map_zero _)
  · rw [dif_neg hd, if_neg hd, map_zero, map_zero]

end TiltedIsing.Impl.RG.Packet3
