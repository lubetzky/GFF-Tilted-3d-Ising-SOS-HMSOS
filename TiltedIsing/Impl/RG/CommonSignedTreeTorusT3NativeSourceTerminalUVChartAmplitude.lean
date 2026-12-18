-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartOrderJoin
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVFieldHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorJointScalarSourceLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic

/-! # Evaluation of the signed UV chart at a finite source amplitude -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Summing positive source degrees at one connected order gives the
projected vacuum-centered field order based at zero source. -/
theorem physicalT3_uvSmoothChart_connectedOrder_hasSum_at_amplitude
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (k : ℕ)
    {q : ℕ} (I : Fin q ↪ Fin G.modes)
    (hSupport : ∀ j, nativeAdaptedInfraredCutoff (movingNativeChart O) 0
      (physicalT3NativeMomentum G (movingNativeChart O) (I j)) ≠ 0) :
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (Finset.univ.image I))
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let read := sourcedJetChartPolynomial Γ[T] e κ ρ s (2 * G.modes)
      (fun a x => physicalT3SiteGenerator G (movingNativeChart O) (a, x))
    let centered Y := physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites Y 0 (k+1) -
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0 (k+1) • (1 : Algebra G.modes)
    HasSum (fun m : ℕ => ∑ w : Fin (m+1) → E, (∏ j, X (w j)) •
      project (read (∑ owner : Fin (m+1) → Fin (k+1),
        ∑ p : {p : Fin (k+1) → TorusFirstTreesInput T
          (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) //
            VacuumTorusAllocationIncident w owner p},
        ∑ h : UVNativeTupleHistory p.val,
          physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o w κ ρ s hρ hs ⟨k,owner,p,h⟩)))
      (project (centered X - centered 0)) := by
  intro project e read centered
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
  let H := PhysicalTorusOuterHistory J (k+1) G.modes
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let amp (h : H) (Y : CoefficientRgFiniteSource E) :=
    physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
      (torusFirstStepProjectSources T E Y) C L h
  let word (h : H) := if 2 ≤ physicalT3OuterEmittedDegree h then
    physicalT3OuterEmittedWord h else 0
  have hAmp (h : H) (Y : CoefficientRgFiniteSource E) : AnalyticAt ℂ (amp h) Y := by
    unfold amp physicalT3OuterEmissionAmplitude outerBBFProduct
    dsimp only
    exact ((analyticAt_const.mul (Finset.univ.analyticAt_fun_prod (fun i _ =>
      outerSourceAmplitude_analyticAt F β ξ hT cut G.twist E (h.1 i) Y))).mul
        analyticAt_const).mul analyticAt_const
  have hTail (h : H) : HasSum (fun m : ℕ => ∑ w : Fin (m+1) → E,
      (∏ j, X (w j)) * coefficientRgSourceTaylorReadout (amp h) w)
      (amp h X - amp h 0) := by
    have ht := PhysicalT3Successor.hasSum_sourceTaylorWords_of_entire (amp h) (hAmp h) X
    have ht := (hasSum_nat_add_iff' 1).mpr ht
    simpa [Finset.sum_range_one, coefficientRgSourceTaylorReadout] using ht
  have hSum := hasSum_sum (s := Finset.univ) (fun h (_ : h ∈ (Finset.univ : Finset H)) =>
    (hTail h).smul_const (project (word h)))
  have hCentered (Y : CoefficientRgFiniteSource E) : centered Y = ∑ h : H, amp h Y • word h := by
    dsimp only [centered]
    rw [physicalT3_uvNativeSourcedFieldOrder_eq_positiveHistorySum F β ξ hT G S O cut r k Y]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hd : 2 ≤ physicalT3OuterEmittedDegree h <;> simp [word, amp, C, L, hd]
  rw [hCentered, hCentered, map_sub, map_sum, map_sum, ← Finset.sum_sub_distrib]
  simp only [map_smul, ← sub_smul]
  refine hSum.congr_fun fun m => ?_
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [physicalT3_uvSmoothChart_connectedOrder_projected F β ξ hT G S O cut r o ho
    w κ ρ s hρ hs k I hSupport, map_sum, Finset.smul_sum]
  simp only [map_smul, amp, word, C, L, project]
  rfl

end TiltedIsing.Impl.RG.Packet3
