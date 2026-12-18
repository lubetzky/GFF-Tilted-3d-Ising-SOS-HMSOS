-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveSectionDet
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveBasedLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveScalarDet
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveMomentInverse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveReciprocal
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityNilpotence
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
import Mathlib.Tactic

/-! # Signed primitive logarithms on the planar correction section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer PowerSeries
open scoped Matrix FirstSourceGaussianBanach

/-- The selected spatial row reserves supply a summable scalar reciprocal
for the full formal compensator determinant at either planar cutoff. -/
theorem physicalT3_nativeUVPlanarSectionReciprocal_of_memberReserves
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (M : ℝ) (hM : VacuumPlanarMemberInverseReserves P O M) (j : Fin 2)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let D := 1 + (X : PowerSeries ℂ) • (J.transpose * C).map PowerSeries.C
    ∃ R : PowerSeries ℂ, R * D.det = 1 ∧ Summable (fun n => ‖coeff n R‖) := by
  intro C J D
  let f (u : Fin 2) (x : Pt) := shellInverseFourierInterpolation
    (fun q => vacuumPlanarSectionDiagonal O j u q * vacuumPlanarSectionJet P u q)
    (rgIntegerDisplacement x)
  let A (u : Fin 2) : Matrix V V ℂ := Matrix.of (fun x y => f u (x.val-y.val))
  let d (u : Fin 2) : PowerSeries ℂ :=
    (1 + (X : PowerSeries ℂ) • (A u).map PowerSeries.C).det
  have hDet : D.det = ∏ u, d u :=
    physicalT3_nativeUVPlanarSectionDet_eq_flavourProduct P O j hM V ix
  have hBlock (u : Fin 2) :
      ∃ R : PowerSeries ℂ, R * d u = 1 ∧ Summable (fun n => ‖coeff n R‖) := by
    have hSum : Summable (fun x => ‖f u x‖) := (hM j u).2.2.1
    have hMass : (∑' x, ‖f u x‖) ≤ 1/2 := (hM j u).2.2.2.1
    let e (x : Pt) := (Equiv.neg Pt).trans (Equiv.addLeft x)
    have he (x y : Pt) : e x y = x-y := by simp [e, sub_eq_add_neg]
    exact physicalT3_nativeUVPlanarReducedDetReciprocal_of_rowMass
      (fun x y => f u (x-y)) V (r := 1/2) (by norm_num) (by norm_num)
      (fun x => ((e x).summable_iff.mpr hSum).congr
        (fun y => congrArg (fun z => ‖f u z‖) (he x y)))
      (fun x => by
        rw [← (e x).tsum_eq (fun y => ‖f u y‖)] at hMass
        simpa only [he] using hMass)
  obtain ⟨R₀, he₀, hs₀⟩ := hBlock 0
  obtain ⟨R₁, he₁, hs₁⟩ := hBlock 1
  refine ⟨R₀ * R₁, ?_, ?_⟩
  · rw [hDet, Fin.prod_univ_two, mul_mul_mul_comm, he₀, he₁, mul_one]
  · simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hs₀ hs₁

/-- For the complete planar section the primitive logarithm has a signed
sum over correction orders. The constant primitive moment is inverted
in the correction variable using the actual cutoff matrix and the
spatial reserves of the selected member. -/
theorem physicalT3_nativeUVPlanarSectionLog_hasSum_of_memberReserves
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (M : ℝ) (hM : VacuumPlanarMemberInverseReserves P O M) (j : Fin 2)
    {m l : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace l)
    (input : PowerSeries (Algebra m)) :
    let C₀ := vacuumPlanarSpatial_sectionCutoffMatrix O j V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let F := PowerSeries.mk (fun r : ℕ => PowerSeries.mk (fun k =>
      ((r.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C₀ LinearMap.id emit (coeff k (input^r))))
    coeff 0 input = bilinearForm m J →
    (∀ k, ExteriorAlgebra.algebraMapInv (coeff k input) = (0 : ℂ)) →
    ∃ U : PowerSeries (Algebra l),
      let L := physicalT3NativeUVPlanarLiftCorrection U
      let u := ∑' n, coeff n U
      let H := physicalT3NativeUVPlanarSumCorrectionActivity F
      coeff 0 U = 1 ∧ coeff 0 F = 1 ∧ u * coeff 0 H = 1 ∧
      ∀ k, HasSum (fun r : ℕ => coeff k (firstSourceOrdinaryLogCoefficient (L*F) r))
        (firstSourceOrdinaryLogCoefficient (C u * H) k) := by
  intro C₀ J F hInput hAug
  obtain ⟨R, hR, hsR⟩ := physicalT3_nativeUVPlanarSectionReciprocal_of_memberReserves
    P O M hM j V ix
  let E := vacuumPlanarSpatial_shellMomentLinear C₀ LinearMap.id emit
  have hE (v) : finiteVolumeShellMoment C₀ LinearMap.id emit v = E v := by
    simp only [finiteVolumeShellMoment, E, vacuumPlanarSpatial_shellMomentLinear,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  obtain ⟨N, hN⟩ := fieldActivityExterior_isNilpotent input hAug
  have hF (k : ℕ) : Summable (fun r => ‖coeff k (coeff r F)‖) := by
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro r hr
    have hnr : N ≤ r := Nat.le_of_not_lt (fun h => hr (Finset.mem_range.mpr h))
    simp only [F, coeff_mk, pow_eq_zero_of_le hnr hN, map_zero, hE, smul_zero]
    exact norm_zero
  let F₀ := PowerSeries.map (constantCoeff : PowerSeries (Algebra l) →+* Algebra l) F
  have hF₀ : Summable (fun r => ‖coeff r F₀‖) := by
    simpa only [F₀, coeff_map, ← coeff_zero_eq_constantCoeff] using hF 0
  have hScalar := physicalT3_nativeUVPlanarPrimitiveZeroMoment_eq_scalarDet C₀ J emit input hInput
  obtain ⟨U, hU, hsU⟩ := physicalT3_nativeUVPlanarMomentInverse_of_scalarInverse F₀ R hF₀ hsR
    (hScalar ▸ hR)
  have hOne : coeff 0 F = 1 := by
    ext k
    simp only [F, coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]
    by_cases hk : k = 0
    · subst k
      simp only [coeff_one, ite_true, hE]
      exact vacuumPlanarSpatial_shellMomentLinear_one C₀ LinearMap.id emit
    · simp [coeff_one, hk, hE]
  have hU₀ : coeff 0 U = 1 := by
    have h := congrArg constantCoeff hU
    simp only [map_mul, map_one, ← coeff_zero_eq_constantCoeff, F₀, coeff_map,
      hOne, map_one, mul_one] at h
    exact h
  have hLog k := physicalT3_nativeUVPlanarNormalizedPrimitiveLog_hasSum_of_inverse
    F U hF hsU hOne hU₀ hU k
  exact ⟨U, hU₀, hOne, (hLog 0).1, fun k => (hLog k).2⟩

end TiltedIsing.Impl.RG.Packet3
