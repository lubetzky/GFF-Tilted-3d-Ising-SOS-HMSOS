-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowCompositionMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowComposition
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveMomentSplit
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment

/-! # Resummed correction moments on the literal planar window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

/-- Summing the signed correction moments on the actual finite planar
section gives the same absorbed physical coefficient at every primitive
order, after normalization by the full zero-primitive-activity unit.
The moment inserts the actual compensated window at every correction
arity and retains the same covariance and survivor map throughout. -/
theorem physicalT3_masked_nativeUVPlanarPrimitiveWindowResummedMoments_of_denominator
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
      (∀ j, HasSum (fun r : ℕ => ((r.factorial : ℂ)⁻¹) •
        finiteVolumeShellMoment C LinearMap.id emit (PowerSeries.coeff j (input^r)))
        (stage (PowerSeries.coeff j
          (vacuumPlanarSpatial_activityExp (input - PowerSeries.C (bilinearForm m J)))))) ∧
      ∀ k,
        vacuumPlanarSpatial_positivePart l
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k) =
        vacuumPlanarSpatial_positivePart l (firstSourceOrdinaryLogCoefficient
          (PowerSeries.mk (fun j => (↑u⁻¹ : Algebra l) *
            ∑' r : ℕ, ((r.factorial : ℂ)⁻¹) •
              finiteVolumeShellMoment C LinearMap.id emit (PowerSeries.coeff j (input^r)))) k) := by
  intro O J C A K R fast B W L X site absorbed input stage hA
  obtain ⟨u, hu, hComposition⟩ :=
    physicalT3_masked_nativeUVPlanarPrimitiveWindowComposition_of_denominator
      Q P i y e sites patch Z hZ loc x hsite V ix hd hV cut hcut₂ hcut emit hA
  let H := input - PowerSeries.C (bilinearForm m J)
  have hH : input = H + PowerSeries.C (bilinearForm m J) := (sub_add_cancel ..).symm
  have hInput := physicalT3_masked_nativeUVPlanarPrimitiveWindow_eq_compensator_add_siteLog
    Q P i y e sites patch Z hZ loc x hsite V ix hV cut hcut₂ hcut
  dsimp only at hInput
  let outer := (externalCovarianceFunctional fast).comp
    (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap
  let M := firstSourceExternalMomentSeries outer X
  let P₀ := PowerSeries.mk (fun k =>
    vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient M k))
  have hLift := vacuumPlanarSpatial_sectionLift_eq_physical
    (P.K i) y x sites V ix O.shell.p hd
  dsimp only at hLift
  rw [hLift] at hInput
  change input = PowerSeries.C (bilinearForm m J) + P₀ at hInput
  have hHP : H = P₀ := by
    change input - PowerSeries.C (bilinearForm m J) = P₀
    rw [hInput, add_comm, add_sub_cancel_right]
  have hZero : PowerSeries.coeff 0 H = 0 := by
    rw [hHP, PowerSeries.coeff_mk]
    simp [firstSourceOrdinaryLogCoefficient]
  have hAug (j : ℕ) : ExteriorAlgebra.algebraMapInv (PowerSeries.coeff j H) = (0 : ℂ) := by
    rw [hHP, PowerSeries.coeff_mk]
    simp only [vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Algebra.linearMap_apply, grassmannScalarPart_eq_augmentation,
      map_sub, AlgHom.toLinearMap_apply, AlgHom.commutes]
    exact sub_self _
  let E := (vacuumPlanarSpatial_shellMomentLinear C LinearMap.id emit).toLinearMap
  have hMoments (j : ℕ) :
      HasSum (fun r : ℕ => ((r.factorial : ℂ)⁻¹) • E (PowerSeries.coeff j (input^r)))
        (stage (PowerSeries.coeff j (vacuumPlanarSpatial_activityExp H))) := by
    rw [hH]
    exact physicalT3_nativeUVPlanarPrimitiveMoments_hasSum_of_compensator
      H J hZero hAug E j
  refine ⟨u, hu, hMoments, fun k => ?_⟩
  have hSum (j : ℕ) := (hMoments j).tsum_eq
  have hSeries : (PowerSeries.mk (fun j => (↑u⁻¹ : Algebra l) *
      ∑' r : ℕ, ((r.factorial : ℂ)⁻¹) • E (PowerSeries.coeff j (input^r)))) =
      PowerSeries.mk (fun j => (↑u⁻¹ : Algebra l) *
        stage (PowerSeries.coeff j (vacuumPlanarSpatial_activityExp H))) := by
    simp only [hSum]
  change _ = vacuumPlanarSpatial_positivePart l (firstSourceOrdinaryLogCoefficient
    (PowerSeries.mk (fun j => (↑u⁻¹ : Algebra l) *
      ∑' r : ℕ, ((r.factorial : ℂ)⁻¹) • E (PowerSeries.coeff j (input^r)))) k)
  rw [hSeries]
  exact hComposition k

end TiltedIsing.Impl.RG.Packet3
