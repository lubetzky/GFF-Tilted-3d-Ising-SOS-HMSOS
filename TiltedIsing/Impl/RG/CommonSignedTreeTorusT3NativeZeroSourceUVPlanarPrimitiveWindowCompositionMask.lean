-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveComposition
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionCoordinates
import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini

/-! # The compensated finite planar correction in original-site variables -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The positive logarithm of the compensated finite window, using its
literal primitive-order raw input, agrees with the original-site log
on the absorbed covariance. The determinant guard refers to this very
section. The same surviving map is used in both computations. -/
theorem physicalT3_masked_nativeUVPlanarPrimitiveWindowComposition_of_denominator
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ patch) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) {m l : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hd : ∀ v : V, sites.symm (-v.val) < d)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ cut) (hcut : Fintype.card (Fin 2 × V) ≤ cut)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace l) :
    let O := P.O i y
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let A := 1 + J.transpose * C
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap
      ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => (P.K i).covariance.kernel y (x u - x v)
    let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K i).externalKernel y (x u - v.val))
    let W := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K i).externalKernel y (v.val - x u))
    let L := firstStepGaussianLinearGeneratorMap B W
    let X := ∑ w ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w
    let site := fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W v b)
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod ((emit.comp R).comp L))).toLinearMap
    let input := PowerSeries.mk (fun k => vacuumPlanarSpatial_rawPolynomial V cut ix
      (physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
        (uvPlanarFitsIn Z) k))
    let stage (Y : Algebra m) := finiteVolumeShellMoment C LinearMap.id emit (Y * bilinearExp m J)
    A.det ≠ 0 →
    ∃ u : (Algebra l)ˣ, (u : Algebra l) = stage 1 ∧
      ∀ k,
        vacuumPlanarSpatial_positivePart l
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k) =
        vacuumPlanarSpatial_positivePart l
          (firstSourceOrdinaryLogCoefficient (PowerSeries.mk (fun j => (↑u⁻¹ : Algebra l) *
            stage (PowerSeries.coeff j
              (vacuumPlanarSpatial_activityExp (input - PowerSeries.C (bilinearForm m J)))))) k) := by
  intro O J C A K R fast B W L X site absorbed input stage hA
  have hLift := vacuumPlanarSpatial_sectionLift_eq_physical
    (P.K i) y x sites V ix O.shell.p hd
  dsimp only at hLift
  have hInput := physicalT3_masked_nativeUVPlanarPrimitiveWindow_eq_compensator_add_siteLog
    Q P i y e sites patch Z hZ loc x hsite V ix hV cut hcut₂ hcut
  dsimp only at hInput
  rw [hLift] at hInput
  let outer := (externalCovarianceFunctional fast).comp
    (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap
  let M := firstSourceExternalMomentSeries outer X
  let connected := PowerSeries.mk (fun k =>
    vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient M k))
  change input = PowerSeries.C (bilinearForm m J) + connected at hInput
  have hConnected : input - PowerSeries.C (bilinearForm m J) = connected := by
    rw [hInput, add_comm, add_sub_cancel_right]
  have hA' : (1 + J.transpose * (C + 0)).det ≠ 0 := by simpa only [add_zero] using hA
  have hCompose := physicalT3_nativeUVPlanarPrimitiveComposition_of_denominator
    fast C 0 J B W emit X hA'
  dsimp only at hCompose
  simp only [add_zero] at hCompose
  have hStage (Y : Algebra m) :
      finiteVolumeShellMoment 0 LinearMap.id emit (finiteVolumeShellMoment C
        LinearMap.id LinearMap.id (Y * bilinearExp m J)) = stage Y := by
    simpa only [add_zero] using
      (lastMode_selectedMoment_add_covariance C 0 emit (Y * bilinearExp m J)).symm
  simp only [hStage] at hCompose
  have hM : (PowerSeries.mk fun k => ((k.factorial : ℂ)⁻¹) •
      finiteVolumeShellMoment fast LinearMap.id L (X^k)) = M := rfl
  rw [hM] at hCompose
  rw [hConnected]
  simpa only [absorbed, site, K, A, R, L, connected] using hCompose

end TiltedIsing.Impl.RG.Packet3
