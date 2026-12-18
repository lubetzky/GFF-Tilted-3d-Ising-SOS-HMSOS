-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardPartitionFactorization
public import TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.SharpTwoEdgeWardTorusFourier
import TiltedIsing.Impl.RG.ReferenceUVFormalLogReadout
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # The scale-zero formal logarithm read on polarized labels: (O2-0), (O2b) identities

Route X, the partition half of (U), obligation (O2). This file proves the exact
identities that carry the ultraviolet estimates to the projected scale-zero logarithm
`π_N([gʳ] log Z_N)` of `SharpTwoEdgeWardPartitionFactorization.lean`:

* (O2-0) `referenceUV_potentialFourier_gaussianTorusPotential`: for the source's Gaussian
 reference potential (manuscript, `v₀(y) = π⁻¹e^{-|y|²}`), the Haar Fourier
 readout of the periodized potential `referenceUV_gaussianTorusPotential L` is the Ward
 sample `gmt20WardPotentialSample P L`. Hence the Ward interaction is the spatial bare
 interaction of this potential, which satisfies the potential bounds with constants
 independent of `L ≥ 1` (`referenceUV_gaussianTorusPotential_bounds`).
* (O2b, polarization) `gmt20WardScaleZeroLog_irProjection_eq_fullLabel`: `r! π_N([gʳ] log Z_N)`
 is the full-label coefficient of the formal source logarithm with `r` copies of the
 interaction and the infrared projection as retained-generator map. The proof passes through
 the repeated Gaussian cumulant (`firstSourceGaussianRepeatedCumulant_log_coefficient`) and the
 naturality of the external functional in the retained generators.
-/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Grassmann PowerSeries

/-! ## (O2-0)

The Fourier readout of the periodized Gaussian -/

/-- `∫_{ℝ/Lℤ} θ_L(t) e_{-b}(t) dt = √π e^{-(2πb/L)²/4}`. -/
theorem referenceUV_thetaCircle_fourier_integral (L : ℝ) [hL : Fact (0 < L)] (b : ℤ) :
    ∫ t : AddCircle L, (referenceUV_thetaCircle L t : ℂ) * fourier (-b) t =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((2 * Real.pi / L * b : ℝ) : ℂ) ^ 2 / 4) := by
  rw [← AddCircle.intervalIntegral_preimage L 0, zero_add]
  have h (t : ℝ) : (referenceUV_thetaCircle L (t : AddCircle L) : ℂ) * fourier (-b) (t : AddCircle L) =
      (periodizedGaussianOne L t : ℂ) * circleCharacter L (-b) t := by
    rw [referenceUV_thetaCircle_coe, fourier_coe_apply]
    congr 1
    unfold circleCharacter
    congr 1
    push_cast
    ring
  simp_rw [h]
  exact intervalIntegral_periodizedGaussianOne_mul hL.out b

/-- **(O2-0) The Gaussian reference potential has the Ward samples as Haar Fourier readout.**
For the source's Gaussian (`hP`), `∫ v_L(z) e_{-p}(z) dz = e^{-|2πp/L|²/4}` for every `p`. -/
theorem referenceUV_potentialFourier_gaussianTorusPotential (P : GMT20WardTorusParameters)
    (hP : P.adaptedPotential = gmt20GaussianPotential) (L : ℝ) [Fact (0 < L)] :
    referenceUV_potentialFourier L (referenceUV_gaussianTorusPotential L) =
      gmt20WardPotentialSample P L := by
  funext p
  unfold referenceUV_potentialFourier referenceUV_densityPhase gmt20WardPotentialSample
  rw [P.adaptedPotentialFourier_of_gaussian hP]
  have hpt (z : ReferenceUVSquareTorus L) :
      referenceUV_gaussianTorusPotential L z * (fourier (-p.1) z.1 * fourier (-p.2) z.2) =
        ((Real.pi : ℂ)⁻¹) * (((referenceUV_thetaCircle L z.1 : ℂ) * fourier (-p.1) z.1) *
          ((referenceUV_thetaCircle L z.2 : ℂ) * fourier (-p.2) z.2)) := by
    simp only [referenceUV_gaussianTorusPotential]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (fun t : AddCircle L => (referenceUV_thetaCircle L t : ℂ) * fourier (-p.1) t)
      (fun t : AddCircle L => (referenceUV_thetaCircle L t : ℂ) * fourier (-p.2) t),
    referenceUV_thetaCircle_fourier_integral, referenceUV_thetaCircle_fourier_integral]
  have hπ0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hπ : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = Real.pi := by
    rw [← Complex.cpow_add _ _ hπ0]
    norm_num
  calc ((Real.pi : ℂ)⁻¹) * (((Real.pi : ℂ) ^ (1 / 2 : ℂ) *
          Complex.exp (-((2 * Real.pi / L * p.1 : ℝ) : ℂ) ^ 2 / 4)) *
        ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-((2 * Real.pi / L * p.2 : ℝ) : ℂ) ^ 2 / 4)))
        = ((Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
          (Complex.exp (-((2 * Real.pi / L * p.1 : ℝ) : ℂ) ^ 2 / 4) *
            Complex.exp (-((2 * Real.pi / L * p.2 : ℝ) : ℂ) ^ 2 / 4)) := by ring
    _ = _ := by
      rw [hπ, inv_mul_cancel₀ hπ0, one_mul, ← Complex.exp_add, Complex.ofReal_exp]
      congr 1
      simp only [Prod.smul_mk, smul_eq_mul]
      push_cast
      ring

/-! ## Naturality of the external functional in the retained generators -/

/-- The external Gaussian functional commutes with a linear map of the retained generators. -/
theorem externalCovarianceFunctional_map_prodMap {n d e : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prodMap t) F) =
      ExteriorAlgebra.map t (externalCovarianceFunctional C F) := by
  let φ : GeneratorSpace n × GeneratorSpace d →ₗ[ℂ] GeneratorSpace n × GeneratorSpace e :=
    LinearMap.id.prodMap t
  have hinl : φ.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e) := by
    ext x <;> simp [φ]
  have hinr : φ.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e)).comp t := by
    ext x <;> simp [φ]
  have hinl_apply (X : Algebra n) :
      ExteriorAlgebra.map φ (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
        ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace e)) X := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinl]
  have hinr_apply (X : Algebra d) :
      ExteriorAlgebra.map φ (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace e))
          (ExteriorAlgebra.map t X) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinr,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have he : (externalCovarianceFunctional (d := e) C).comp (ExteriorAlgebra.map φ).toLinearMap =
      (ExteriorAlgebra.map t).toLinearMap.comp (externalCovarianceFunctional (d := d) C) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, v, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul,
      hinl_apply, hinr_apply, externalCovarianceFunctional_separated, map_smul]
  exact LinearMap.congr_fun he F

/-- The external substitution with retained-generator map `P` factors through the identity
substitution. -/
theorem referenceUV_externalSubstitution_eq_map_id {n d : ℕ}
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (x : Algebra n) :
    referenceUV_externalSubstitution P x =
      ExteriorAlgebra.map (LinearMap.id.prodMap P)
        (referenceUV_externalSubstitution LinearMap.id x) := by
  have hφ : (LinearMap.id.prodMap P).comp
      (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace n) +
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace n)).comp LinearMap.id) =
      LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) +
        (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)).comp P := by
    ext z <;> simp
  unfold referenceUV_externalSubstitution
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hφ]

/-! ## The ordinary logarithm coefficient -/

/-- An algebra map commutes with the ordinary logarithm coefficient. -/
theorem firstSourceOrdinaryLogCoefficient_map_algHom {B B' : Type*} [Ring B] [Algebra ℂ B]
    [Ring B'] [Algebra ℂ B'] (φ : B →ₐ[ℂ] B') (f : PowerSeries B) (n : ℕ) :
    φ (firstSourceOrdinaryLogCoefficient f n) =
      firstSourceOrdinaryLogCoefficient (PowerSeries.map φ.toRingHom f) n := by
  unfold firstSourceOrdinaryLogCoefficient
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]
  congr 1
  rw [show (PowerSeries.map φ.toRingHom f - 1) ^ r = PowerSeries.map φ.toRingHom ((f - 1) ^ r) by
    rw [RingHom.map_pow, RingHom.map_sub, RingHom.map_one], PowerSeries.coeff_map]
  rfl

/-- The coefficients of the scale-zero formal logarithm are the ordinary logarithmic
coefficients of the moment series of the band `(0, N]`. -/
theorem gmt20WardScaleZeroLog_coeff_eq_ordinaryLog (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N r : ℕ) :
    ((coeff r (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N)) :
        Algebra.even _) : Algebra _) =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        (externalCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N))
        (referenceUV_externalSubstitution LinearMap.id
          (referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L)))) r := by
  set Z := gmt20WardScaleZeroPartitionSeries P L hL N with hZdef
  have hZ : MvPowerSeries.constantCoeff Z = 1 :=
    referenceUV_torusPartitionSeries_constantCoeff L hL 0 N N LinearMap.id _ _
  have h1 : coeff r (referenceUV_formalLog Z) =
      MvPowerSeries.coeff (Finsupp.single () r) (referenceUV_finiteLog r (Z - 1)) :=
    referenceUV_formalSourceLog_coeff_eq_finiteLog Z hZ (Finsupp.single () r) r (by simp)
  set F := firstSourceExternalMomentSeries
    (externalCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N))
    (referenceUV_externalSubstitution LinearMap.id
      (referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L))) with hF
  have hmap : PowerSeries.map (Algebra.even _).val.toRingHom Z = F := by
    ext n
    rw [PowerSeries.coeff_map]
    have hc := gmt20WardScaleZeroPartitionSeries_coeff P L hL N n
    rw [← hZdef] at hc
    refine hc.trans ?_
    simp only [hF, firstSourceExternalMomentSeries, PowerSeries.coeff_mk, map_pow]
  rw [h1]
  unfold referenceUV_finiteLog firstSourceOrdinaryLogCoefficient
  rw [map_sum]
  simp only [AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (MvPowerSeries.coeff (Finsupp.single () r)) ((((-1 : ℂ) ^ (k - 1)) / (k : ℂ)) • (Z - 1) ^ k) =
      (((-1 : ℂ) ^ (k - 1)) / (k : ℂ)) • (MvPowerSeries.coeff (Finsupp.single () r)) ((Z - 1) ^ k)
    from rfl, Subalgebra.coe_smul]
  congr 1
  rw [← hmap, show (PowerSeries.map (Algebra.even _).val.toRingHom Z - 1) ^ k =
      PowerSeries.map (Algebra.even _).val.toRingHom ((Z - 1) ^ k) by
    rw [RingHom.map_pow, RingHom.map_sub, RingHom.map_one], PowerSeries.coeff_map]
  rfl

/-- **(O2b) Polarization.** `r!` times the infrared projection of `[gʳ] log Z_N` is the
full-label coefficient of the formal source logarithm with `r` copies of the interaction and
the infrared projection as retained-generator map. -/
theorem gmt20WardScaleZeroLog_irProjection_eq_fullLabel (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N r : ℕ) :
    (r.factorial : ℂ) • ((referenceIRProjection L hL N
        (coeff r (referenceUV_formalLog (gmt20WardScaleZeroPartitionSeries P L hL N))) :
          Algebra.even (referenceIRDim L hL)) : Algebra (referenceIRDim L hL)) =
      ((MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin r)))
        (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL 0 N N
          (partialGeneratorMap (referenceIRSelector L hL N))
          (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 (gmt20WardPotentialSample P L))
          (fun _ => (referenceDensityTorusInteraction_even_zeroScalar L hL N 1 _).1))) :
          Algebra.even (referenceIRDim L hL)) : Algebra (referenceIRDim L hL)) := by
  rw [referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant,
    firstSourceGaussianRepeatedCumulant_log_coefficient]
  congr 1
  rw [referenceIRProjection, evenExteriorMap_coe, gmt20WardScaleZeroLog_coeff_eq_ordinaryLog]
  change ExteriorAlgebra.map (partialGeneratorMap (referenceIRSelector L hL N)) _ = _
  rw [firstSourceOrdinaryLogCoefficient_map_algHom]
  congr 1
  ext n
  rw [PowerSeries.coeff_map]
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  change ExteriorAlgebra.map (partialGeneratorMap (referenceIRSelector L hL N)) _ = _
  rw [map_smul, ← map_pow, ← map_pow, referenceUV_externalSubstitution_eq_map_id
    (partialGeneratorMap (referenceIRSelector L hL N)), externalCovarianceFunctional_map_prodMap]

end TiltedIsing.Impl.RG
