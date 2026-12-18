-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVFormalSourceRestriction
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardPartitionFactorization
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardModulation
import TiltedIsing.Impl.RG.ReferenceDensityFullBubbleBound
import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedMarkedScalar
import TiltedIsing.Impl.RG.SharpTwoEdgeWardModulationPartition
import Mathlib.Tactic

/-! # Two differentiated source marks in a formal shell partition -/

public section

open MvPowerSeries
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- Differentiate once at a source before restricting the occupied labels. -/
theorem referenceUV_sourceDerivative_killCompl_eq_logProduct
    {V U A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (e : U ↪ V) (Z : (MvPowerSeries V A)ˣ) (hZ : (Z : MvPowerSeries V A).constantCoeff = 1)
    (i : V) :
    killCompl e (pderiv i (Z : MvPowerSeries V A)) =
      killCompl e (Z : MvPowerSeries V A) *
        killCompl e (pderiv i (referenceUV_formalSourceLog Z)) := by
  rw [referenceUV_pderiv_formalSourceLog Z hZ, referenceUV_logDerivative, ← map_mul, ← mul_assoc,
    Units.mul_inv, one_mul]

/-- The coefficient with both density marks comes from the twice-marked
logarithm and the product of the two once-marked logarithms. The formal
formula applies through any restriction of the occupied labels. -/
theorem referenceUV_twoSourceDerivative_killCompl_eq_logProducts
    {V U A : Type*} [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (e : U ↪ V) (Z : (MvPowerSeries V A)ˣ) (hZ : (Z : MvPowerSeries V A).constantCoeff = 1)
    (i j : V) :
    let W := referenceUV_formalSourceLog (Z : MvPowerSeries V A)
    killCompl e (pderiv i (pderiv j (Z : MvPowerSeries V A))) =
      killCompl e (Z : MvPowerSeries V A) *
        (killCompl e (pderiv i (pderiv j W)) +
          killCompl e (pderiv i W) * killCompl e (pderiv j W)) := by
  intro W
  have h (k : V) : pderiv k (Z : MvPowerSeries V A) = Z * pderiv k W := by
    dsimp only [W]
    rw [referenceUV_pderiv_formalSourceLog Z hZ, referenceUV_logDerivative, ← mul_assoc,
      Units.mul_inv, one_mul]
  rw [h j, (pderiv i).leibniz, h i]
  simp only [smul_eq_mul, map_add, map_mul]
  ring

/-- The covariance split at scale zero with infrared projection applies
to a Grassmann word with any finite collection of source insertions. -/
theorem referenceUV_fullWick_eq_irExpectation_after_band
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (x : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    let h := referenceDensityTorusIRScaleIndex L-1
    gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h N N) x =
      gaussianCovarianceFunctional (referenceIRCovariance L hL)
        (ExteriorAlgebra.map (partialGeneratorMap (referenceIRSelector L hL N))
          (externalCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N)
            (referenceUV_externalSubstitution LinearMap.id x))) := by
  intro h
  have hIR : ∀ k, referenceDensityScaleCutoff L h k = 0 :=
    referenceDensityScaleCutoff_at_infraredEndpoint_eq_zero L hL
  let y := externalCovarianceFunctional (-referenceUV_bandCovariance L hL 0 N N)
    (referenceUV_externalSubstitution LinearMap.id x)
  have hs : gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h N N) x =
      gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h 0 N) y := by
    apply smul_one_algebraZero_injective
    rw [← externalCovarianceFunctional_substitution_zero,
      ← externalCovarianceFunctional_substitution_zero,
      referenceUV_bandCovariance_split L hL h 0 N N,
      add_comm (-referenceUV_bandCovariance L hL h 0 N),
      referenceUV_externalSubstitution_integrate_add]
  rw [hs, referenceUV_bandCovariance_infrared_eq_comp L hL N h hIR]
  rfl

/-- The scalar coordinate of every vacuum cumulant is independent of
modulation, including for the singular scale-zero band. A choice of
infrared projection does not affect that coordinate. -/
theorem referenceUV_vacuumCumulant_emptyCoord_modulated_eq
    (L : ℝ) (hL : 0 < L) (N : ℕ) (σ : ℝ × ℝ) (vHat : ℤ × ℤ → ℂ)
    (r : ℕ) {d : ℕ} (J : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ]
      GeneratorSpace d) :
    let C := -referenceUV_bandCovariance L hL 0 N N
    let V := referenceDensityTorusInteraction L hL N 1 vHat
    let W := referenceDensityTorusInteraction L hL N 1 (referenceDensityModulatedSample σ vHat)
    (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
      (fun _ : Fin r => referenceUV_externalSubstitution J W)) =
    (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
      (fun _ : Fin r => referenceUV_externalSubstitution J V)) := by
  intro C V W
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL N)
  let J₀ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0 := 0
  refine (referenceUV_cumulant_emptyCoord_eq_of_externalMaps C (fun _ : Fin r => W) J J₀).trans ?_
  refine Eq.trans (congrArg ((monomialBasis 0).coord ∅) ?_)
    (referenceUV_cumulant_emptyCoord_eq_of_externalMaps C (fun _ : Fin r => V) J J₀).symm
  have hm (S : Finset (Fin r)) :
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (fun _ => referenceUV_externalSubstitution J₀ W)).prod =
      externalCovarianceFunctional C ((S.sort (· ≤ ·)).map (fun _ => referenceUV_externalSubstitution J₀ V)).prod := by
    simp only [List.map_const', List.prod_replicate, Finset.length_sort, ← map_pow]
    change externalCovarianceFunctional C (referenceUV_externalSubstitution 0 (W ^ S.card)) =
      externalCovarianceFunctional C (referenceUV_externalSubstitution 0 (V ^ S.card))
    rw [externalCovarianceFunctional_substitution_zero, externalCovarianceFunctional_substitution_zero]
    have hd : ∃ c, C = Matrix.diagonal c := by
      unfold C referenceUV_bandCovariance
      exact ⟨_, Matrix.diagonal_neg _⟩
    obtain ⟨c,hc⟩ := hd
    rw [hc]
    exact congrArg (fun z : ℂ => z • (1 : Algebra 0))
      (referenceDensityInteractionMoment_modulated_eq L hL N c σ vHat S.card)
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment, hm]

end TiltedIsing.Impl.RG
