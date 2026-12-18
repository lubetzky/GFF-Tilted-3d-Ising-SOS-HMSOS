-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCompensatedWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCorrectionWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterSiteCoordinate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowCompensator
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarWord
import TiltedIsing.Impl.RG.FirstSourcesOrdinaryExponential
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOuterImages

/-! # The primitive correction input in a finite physical planar window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

attribute [local instance] nativeUVPlanarOuterImagesOrder

/-- The correction input on one finite physical section has the original
compensator at primitive order zero. Every positive primitive coefficient
is the positive part of the original-site outer connected polynomial on
the same patch and section, with the original lift and activity. -/
theorem physicalT3_masked_nativeUVPlanarPrimitiveWindow_eq_compensator_add_siteLog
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
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ cut) (hcut : Fintype.card (Fin 2 × V) ≤ cut) :
    let O := P.O i y
    let setup := sourceFastSetup (P.fast i) y
    let site (j : Fin d) := -firstTreeWindowSite sites d j
    let F := P.K i
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => F.covariance.kernel y (x u - x v)
    let B (u : Fin n) (j : Fin d) := (Real.sqrt P.C.scale : ℂ) * F.externalKernel y (x u - site j)
    let A (u : Fin n) (j : Fin d) := (Real.sqrt P.C.scale : ℂ)⁻¹ * F.externalKernel y (site j - x u)
    let L := firstStepGaussianLinearGeneratorMap B A
    let emit := (vacuumPlanarSpatial_outerSubstitution V O.shell.p
      (vacuumPlanarSpatial_jetGenerator ix)).comp (initialEndpoint_windowGeneratorMap sites d)
    let E := (externalCovarianceFunctional fast).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (emit.comp L))).toLinearMap
    let X := ∑ w ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ F.weights e 0) w
    let M := firstSourceExternalMomentSeries E X
    let K := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn Z)
    PowerSeries.mk (fun k => vacuumPlanarSpatial_rawPolynomial V cut ix (K k)) =
      PowerSeries.C (bilinearForm m (vacuumPlanarSpatial_windowCompensator setup V ix)) +
        PowerSeries.mk (fun k =>
          vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient M k)) := by
  classical
  intro O setup site F fast B A L emit E X M K
  ext k
  simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C]
  cases k with
  | zero =>
    have hLog : firstSourceOrdinaryLogCoefficient M 0 = 0 := by
      simpa only [firstSourceOrdinaryLogSeries, PowerSeries.coeff_mk] using
        firstSourceOrdinaryLogSeries_zero M
    simp only [hLog, map_zero, add_zero, ite_true]
    have hScale : O.shell.dStar.val = setup.s0.val := congrArg Subtype.val (P.chart i y).1
    change vacuumPlanarSpatial_rawPolynomial V cut ix
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val)).value = _
    rw [hScale]
    change vacuumPlanarSpatial_rawPolynomial V cut ix
      (JetKernel.localize O.shell.p setup.s0.val (coefficientRgCompensatingJet setup.y)).value = _
    rw [vacuumPlanarSpatial_rawPolynomial_eq_quadratic V cut ix _ hcut₂]
    · rw [vacuumPlanarSpatial_compensatingJet_polynomial,
        vacuumPlanarSpatial_windowCompensator_bilinearForm]
    · intro n a x hn
      rw [vacuumPlanarSpatial_compensatingJet_eq_localize]
      simp [JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite, hn]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    have hsmall : 2 * P.C.scale < firstIntegrationBoundaryScale F.weights := by
      simpa only [F, P.scale_eq, P.weight_eq] using P.small i
    have hprofile : ∀ q, F.externalMultiplier y q =
        firstStepFamilyPeriodicExternal F.weights firstParametersProfile.toFun (2 * P.C.scale) q := by
      simpa only [F, P.weight_eq] using P.external_eq i y
    have hOrder := physicalT3_nativeUVPlanarOuterWindow_eq_siteLogPositive_of_subset Q F y
      (F.movingExternalKernel_even_of_profile y hsmall hprofile)
      P.packingSize (P.packing i) e sites patch Z hZ loc x hsite V O.shell.p ix hV cut hcut k
    change vacuumPlanarSpatial_positivePart m (firstSourceOrdinaryLogCoefficient M (k+1)) =
      vacuumPlanarSpatial_rawPolynomial V cut ix
        (physicalT3NativeUVPlanarOuterWindowRawMask Q P i y sites
          (uvPlanarFitsIn Z) k) at hOrder
    exact hOrder.symm

end TiltedIsing.Impl.RG.Packet3
