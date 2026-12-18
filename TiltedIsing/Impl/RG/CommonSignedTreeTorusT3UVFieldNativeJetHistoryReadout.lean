-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetOuterRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageOrder

/-! # Native positive-order signed field histories in quotient jet slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem uvField_wedge_sum_receiving
    {d m : ℕ} {A : Type} [Fintype A] (u : Fin d → GeneratorSpace m)
    (receive : Fin d → A → ℂ) (emit : A → GeneratorSpace m) (b : ℂ)
    (h : ∀ i, u i = ∑ a, receive i a • emit a) :
    b • ExteriorAlgebra.ιMulti ℂ d u =
      ∑ v : Fin d → A, (b * ∏ i, receive i (v i)) •
        ExteriorAlgebra.ιMulti ℂ d (fun i => emit (v i)) := by
  let Wedge := (ExteriorAlgebra.ιMulti ℂ d (M := GeneratorSpace m)).toMultilinearMap
  change b • Wedge u = _
  rw [funext h, Wedge.map_sum, Finset.smul_sum]
  simp_rw [Wedge.map_smul_univ, smul_smul]
  rfl

private theorem uvFieldHistory_sum_receivingWords
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ)
    {A : Type} [Fintype A]
    (receive : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → A → ℂ)
    (emit : A → GeneratorSpace G.modes)
    (hReceive : ∀ v, physicalTorusUVRetainedSiteMap G frame O cut r G.sites 0 v =
      ∑ a, receive v a • emit a) :
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let edges := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let history := {h : PhysicalTorusOuterHistory edges (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
    letI : Fintype history := by unfold history PhysicalTorusOuterHistory; infer_instance
    let covariance := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) • 1 =
      ∑ h : history, if 2 ≤ physicalT3OuterEmittedDegree h.val then
        let d := physicalT3OuterEmittedDegree h.val
        let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
        let p (i : Fin d) := physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val i)
        ∑ v : Fin d → A,
          (b * ∏ i, receive (p i) (v i)) • ExteriorAlgebra.ιMulti ℂ d (fun i => emit (v i))
      else 0 := by
  intro X edges history
  let : Fintype history := by unfold history PhysicalTorusOuterHistory; infer_instance
  intro covariance
  let L := physicalTorusUVRetainedSiteMap G frame O cut r G.sites 0
  let term (h : PhysicalTorusOuterHistory edges (k+1) G.modes) :=
    if 2 ≤ physicalT3OuterEmittedDegree h then
      physicalT3OuterEmissionAmplitude F β ξ hT cut G.twist
        (torusFirstStepProjectSources T ∅ X) covariance L h • physicalT3OuterEmittedWord h
    else 0
  refine (physicalT3_uvNativeFieldOrder_eq_positiveHistorySum F β ξ hT G frame O cut r k).trans ?_
  refine (uvFieldHistory_sum_assignment (J := edges) (k := k+1) (m := G.modes) term).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  let d := physicalT3OuterEmittedDegree h.val
  have hDegree (u : Fin d → Fin (2*G.modes)) :
      physicalT3OuterEmittedDegree (h.val.withModeAssignment u) = d := rfl
  by_cases hd : 2 ≤ d
  · simp only [term, hDegree, hd, ite_true, d]
    let slot := colorSumEquiv G.modes (Sum.inl (G.grid.symm (0, 0)))
    refine (uvFieldHistory_sum_fourier_empty F β ξ hT cut G.twist h.val covariance L slot).trans ?_
    let factor := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    let u (i : Fin d) := physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val i)
    exact uvField_wedge_sum_receiving (fun i => L (u i))
      (fun i => receive (u i)) emit factor (fun i => hReceive (u i))
  · simp only [term, hDegree, hd, ite_false, Finset.sum_const_zero, d]

/-- At any positive connected order, the physical native logarithm with
its scalar removed reads the original signed histories in derivative-labelled
receiving words. The BBF amplitude retains its original covariance, mask
and factorial. This readout keeps absolute quotient sites until the
first-leg pinning step. -/
theorem physicalT3_uvNativeFieldOrder_eq_derivativeHistoryWords
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) :
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let B := B₀ * M
    let W := W₀ * M
    let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
    let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
    let D := physicalNativeShellChart (movingNativeChart O)
    let emit := (G.projection D 0).comp
      ((G.projection O 0).comp (uvFieldNativeSectionEmit G O ix))
    let lift := physicalTorusUVSiteLift cut G.twist r G.sites
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    let edges := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let history := {h : PhysicalTorusOuterHistory edges (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
    letI : Fintype history := by unfold history PhysicalTorusOuterHistory; infer_instance
    let covariance := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) • 1 =
      ∑ h : history, if 2 ≤ physicalT3OuterEmittedDegree h.val then
        let d := physicalT3OuterEmittedDegree h.val
        let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
        let p (i : Fin d) := physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val i)
        ∑ v : Fin d → JetLeg × Q[T],
          (b * ∏ i, uvFieldNativeSection_outerReceive G ix C J rB rW G.sites (lift (p i)) (v i)) •
            ExteriorAlgebra.ιMulti ℂ d (fun i => emit (uvFieldNativeSectionVector ix (v i)))
      else 0 := by
  intro τ q I M B₀ W₀ B W C J D emit lift rB rW X edges history
  let : Fintype history := by unfold history PhysicalTorusOuterHistory; infer_instance
  intro covariance
  let RB := (1 + C * J.transpose)⁻¹
  let RW := (1 + J.transpose * C).transpose⁻¹
  let R := firstStepGaussianLinearGeneratorMap (fun i j => RB i j) (fun i j => RW i j)
  let H := uvFieldNativeSection_outerLift G ix rB rW G.sites
  let L := physicalTorusUVRetainedSiteMap G frame O cut r G.sites 0
  have hRet := uvFieldNativeSection_emit_retainedSiteMap G frame O hp hχ ix hden cut r
  have hL (v : GeneratorSpace (Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))) : L v = emit (R (H (lift v))) :=
    DFunLike.congr_fun hRet.symm v
  have hA : (1 + J.transpose * C).det ≠ 0 :=
    (uvFieldNativeSection_inverse_eq_physicalGrid G frame O hp hχ ix hden).1
  have hReceive (v : GeneratorSpace (Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))) :
      L v = ∑ l, uvFieldNativeSection_outerReceive G ix C J rB rW G.sites (lift v) l •
        emit (uvFieldNativeSectionVector ix l) := by
    rw [hL]
    have h := uvFieldNativeSection_absorbedOuterLift_eq_receive G ix
      (sourceFastSetup frame.family frame.member) C hA rB rW G.sites (lift v)
    have hAt : R (H (lift v)) = ∑ l,
        uvFieldNativeSection_outerReceive G ix C J rB rW G.sites (lift v) l •
          uvFieldNativeSectionVector ix l := h
    rw [hAt, map_sum]
    simp only [map_smul]
  exact uvFieldHistory_sum_receivingWords F β ξ hT G frame O cut r k
    (fun v l => uvFieldNativeSection_outerReceive G ix C J rB rW G.sites (lift v) l)
    (fun l => emit (uvFieldNativeSectionVector ix l)) hReceive

end TiltedIsing.Impl.RG.Packet3
