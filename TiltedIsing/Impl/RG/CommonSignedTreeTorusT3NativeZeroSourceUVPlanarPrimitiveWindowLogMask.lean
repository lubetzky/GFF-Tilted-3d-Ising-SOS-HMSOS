-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowResummationMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveSectionLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveWindowResummation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveLogComparison
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # The signed correction logarithm of the original planar window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

local instance nativeUVPlanarWindowUniformMask (l : ℕ) : IsUniformAddGroup (Algebra l) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

noncomputable local instance nativeUVPlanarWindowSMulMask (l : ℕ) : ContinuousSMul ℂ (Algebra l) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra l).norm_smul_le).continuousSMul

private theorem nativeUVPlanarRawPolynomial_even
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (K : Raw) :
    GrassmannEven (vacuumPlanarSpatial_rawPolynomial V cut ix K) := by
  unfold vacuumPlanarSpatial_rawPolynomial
  refine grassmannEven_sum _ _ fun a _ => GrassmannEven.smul ?_ _
  have ha : Even a.1.val := ((Finset.mem_filter.mp a.1.property).2).2
  simp only [grassmannEven_iff_parityMap, List.map_ofFn, Function.comp_def]
  rw [← ExteriorAlgebra.ιMulti_apply, parityMap_ιMulti, ha.neg_one_pow, one_smul]

/-- On the original planar patch at cutoff zero, the positive absorbed
site coefficient is the sum of the signed correction logarithms at
fixed primitive order. The normalization is the full primitive-zero
moment in the correction variable, evaluated on the same section. -/
theorem physicalT3_masked_nativeUVPlanarPrimitiveWindowLog_hasSum_of_memberReserves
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
    let F := PowerSeries.mk (fun r : ℕ => PowerSeries.mk (fun k =>
      ((r.factorial : ℂ)⁻¹) •
        finiteVolumeShellMoment C LinearMap.id emit (PowerSeries.coeff k (input^r))))
    ∀ M : ℝ, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
    ∀ k : ℕ, k ≠ 0 → HasSum (fun r : ℕ => vacuumPlanarSpatial_positivePart l
        (PowerSeries.coeff k (firstSourceOrdinaryLogCoefficient F r)))
        (vacuumPlanarSpatial_positivePart l
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k)) := by
  intro O J C A K R fast B W L X site absorbed input F M hM k hk
  let setup := sourceFastSetup (P.fast i) y
  have hint := vacuumPlanarSpatial_sectionDiagonal_white_integrable setup O hM 0
  have hA : A.det ≠ 0 :=
    (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves setup O M hM 0 hint V ix).1
  have hInput := physicalT3_masked_nativeUVPlanarPrimitiveWindow_eq_compensator_add_siteLog
    Q P i y e sites patch Z hZ loc x hsite V ix hV cut hcut₂ hcut
  have hP₀ : PowerSeries.coeff 0 input = bilinearForm m J := by
    have h := congrArg (PowerSeries.coeff 0) hInput
    simpa [input, J, firstSourceOrdinaryLogCoefficient] using h
  have hAug (k : ℕ) : ExteriorAlgebra.algebraMapInv
      (PowerSeries.coeff k input) = (0 : ℂ) := by
    change ExteriorAlgebra.algebraMapInv (PowerSeries.coeff k
      (PowerSeries.mk (fun k => vacuumPlanarSpatial_rawPolynomial V cut ix
        (physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
          (uvPlanarFitsIn Z) k)))) = 0
    rw [hInput]
    simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk,
      vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.comp_apply, Algebra.linearMap_apply, grassmannScalarPart_eq_augmentation,
      map_sub, AlgHom.toLinearMap_apply, AlgHom.commutes]
    split
    · simp [bilinearForm, pair, psiB, psiW, ExteriorAlgebra.algebraMapInv]
    · simp only [map_zero, Algebra.algebraMap_self_apply, sub_self, add_zero]
  obtain ⟨U, hU₀, hF₀, hLeft, hLog⟩ := physicalT3_nativeUVPlanarSectionLog_hasSum_of_memberReserves
    setup O M hM 0 V ix emit input hP₀ hAug
  obtain ⟨u, hu, hMoments, hRead⟩ :=
    physicalT3_masked_nativeUVPlanarPrimitiveWindowResummedMoments_of_denominator
      Q P i y e sites patch Z hZ loc x hsite V ix hd hV cut hcut₂ hcut emit hA
  let H := physicalT3NativeUVPlanarSumCorrectionActivity F
  have hH₀ : PowerSeries.coeff 0 H = (u : Algebra l) := by
    rw [hu]
    have h :
        (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) •
          finiteVolumeShellMoment C LinearMap.id emit (PowerSeries.coeff 0 (input^n))) =
        finiteVolumeShellMoment C LinearMap.id emit
          (PowerSeries.coeff 0 (vacuumPlanarSpatial_activityExp
            (input - PowerSeries.C (bilinearForm m J))) * bilinearExp m J) :=
      (hMoments 0).tsum_eq
    have hExp : PowerSeries.coeff 0
        (vacuumPlanarSpatial_activityExp (input - PowerSeries.C (bilinearForm m J))) = 1 := by
      simp [vacuumPlanarSpatial_activityExp]
    change PowerSeries.coeff 0 H = finiteVolumeShellMoment C LinearMap.id emit
      (1 * bilinearExp m J)
    rw [hExp] at h
    simp only [H, physicalT3NativeUVPlanarSumCorrectionActivity, F, PowerSeries.coeff_mk]
    exact h
  have hInv : (∑' n, PowerSeries.coeff n U) = (↑u⁻¹ : Algebra l) := by
    calc
      _ = ((∑' n, PowerSeries.coeff n U) * (u : Algebra l)) * (↑u⁻¹ : Algebra l) := by
        rw [mul_assoc, u.mul_inv, mul_one]
      _ = _ := by
        change (∑' n, PowerSeries.coeff n U) * PowerSeries.coeff 0 H = 1 at hLeft
        rw [← hH₀, hLeft, one_mul]
  have hSeries : PowerSeries.C (∑' n, PowerSeries.coeff n U) * H =
      PowerSeries.mk (fun j => (↑u⁻¹ : Algebra l) *
        ∑' r : ℕ, ((r.factorial : ℂ)⁻¹) •
          finiteVolumeShellMoment C LinearMap.id emit (PowerSeries.coeff j (input^r))) := by
    ext j
    simp only [PowerSeries.coeff_C_mul, hInv, H, physicalT3NativeUVPlanarSumCorrectionActivity,
      F, PowerSeries.coeff_mk]
    rfl
  have hTarget :
      vacuumPlanarSpatial_positivePart l (firstSourceOrdinaryLogCoefficient
        (PowerSeries.C (∑' n, PowerSeries.coeff n U) * H) k) =
      vacuumPlanarSpatial_positivePart l
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k) := by
    rw [hSeries]
    exact (hRead k).symm
  have hInputEven :
      PowerSeries.map (parityMap (GeneratorSpace m)).toRingHom input = input := by
    ext j
    simp only [PowerSeries.coeff_map, input, PowerSeries.coeff_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact (grassmannEven_iff_parityMap _).mp (nativeUVPlanarRawPolynomial_even V cut ix _)
  have hComm (i r j : ℕ) : Commute (PowerSeries.coeff i U)
      (PowerSeries.coeff j (PowerSeries.coeff r F)) := by
    simp only [F, PowerSeries.coeff_mk]
    apply Commute.symm
    apply GrassmannEven.commute
    apply GrassmannEven.smul
    apply shellMoment_even
    apply (grassmannEven_iff_parityMap _).mpr
    have h := congrArg (PowerSeries.coeff j) (congrArg (· ^ r) hInputEven)
    simpa only [← map_pow, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h
  have h := ((vacuumPlanarSpatial_positivePart l).toContinuousLinearMap).hasSum (hLog k)
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  change HasSum (fun r : ℕ => vacuumPlanarSpatial_positivePart l
    (PowerSeries.coeff k (firstSourceOrdinaryLogCoefficient
      (physicalT3NativeUVPlanarLiftCorrection U * F) r)))
    (vacuumPlanarSpatial_positivePart l (firstSourceOrdinaryLogCoefficient
      (PowerSeries.C (∑' n, PowerSeries.coeff n U) * H) k)) at h
  rw [hTarget] at h
  refine h.congr_fun fun r => ?_
  rw [physicalT3_nativeUVPlanarBasedLog_positiveCoeff_eq_of_commutingCoeffs
    U F hU₀ hF₀ hComm r k hk]

end TiltedIsing.Impl.RG.Packet3
