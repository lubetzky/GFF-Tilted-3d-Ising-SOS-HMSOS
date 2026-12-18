-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetAbsorbedWords
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSiteOrders

/-! # Lift the actual native outgoing field to the quotient jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Lift the physical spatial output to the original quotient sites and
zero-jet labels. Absorption subsequently generates derivative labels.
The two colour factors include the signed dual and the original units. -/
@[expose] noncomputable def uvFieldNativeSection_outerLift
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2*d))).constr ℂ fun j =>
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let b := (out j).2
    physicalT3OuterOutgoingSiteUnit T G.twist rB rW b •
      ∑ w : Fin 2, uvFieldNativeSectionVector ix
        ((if b then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), x)

/-- The initial quotient-section lift emits the actual physical spatial
output, with the inner cutoff applied and before absorbing the onsite jet. -/
theorem uvFieldNativeSection_emit_outerLift
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) {m d : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    let E := (G.projection O 0).comp (uvFieldNativeSectionEmit G O ix)
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist rB rW out G.grid (movingNativeChart O).shell.p)
    E.comp (uvFieldNativeSection_outerLift G ix rB rW out) = (G.projection O 0).comp f := by
  intro E f
  apply (Pi.basisFun ℂ (Fin (2*d))).ext
  intro j
  simp only [LinearMap.comp_apply, uvFieldNativeSection_outerLift, Module.Basis.constr_basis]
  rw [Pi.basisFun_apply]
  exact uvFieldNativeSection_emit_outerBasis G O ix rB rW out j

/-- With the same site lift as the native logarithm, emit the absorbed
quotient jet field and apply the final native projection. The result is
the retained map of the original outer histories. -/
theorem uvFieldNativeSection_emit_retainedSiteMap
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0)
    (cut : TorusFirstStepCutoff) (r : ℝ) :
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
    let RB := (1 + C * J.transpose)⁻¹
    let RW := (1 + J.transpose * C).transpose⁻¹
    let R := firstStepGaussianLinearGeneratorMap (fun i j => RB i j) (fun i j => RW i j)
    let E := (G.projection O 0).comp (uvFieldNativeSectionEmit G O ix)
    let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
    let H := uvFieldNativeSection_outerLift G ix (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) G.sites
    let L := physicalTorusUVSiteLift cut G.twist r G.sites
    P.comp ((E.comp R).comp (H.comp L)) = physicalTorusUVRetainedSiteMap G frame O cut r G.sites 0 := by
  intro τ q I M B₀ W₀ B W C J RB RW R E P H L
  have hAbsorb : E.comp R = (physicalTorusFieldDiagonalScaling
      (fun i => (physicalTorusUVJetFactor G frame O 0 i)⁻¹)).comp E :=
    uvFieldNativeSection_absorbedEmission_eq_physicalGrid G frame O hp hχ ix hden
  have hLift := uvFieldNativeSection_emit_outerLift G O ix
    (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
  have hE : E.comp H = _ := hLift
  apply LinearMap.ext
  intro v
  have ha := DFunLike.congr_fun hAbsorb (H (L v))
  have he := DFunLike.congr_fun hE (L v)
  simp only [LinearMap.comp_apply] at ha he ⊢
  rw [ha, he]
  simp only [physicalTorusUVRetainedSiteMap, LinearMap.comp_apply, ite_true, P, L]

end TiltedIsing.Impl.RG.Packet3
