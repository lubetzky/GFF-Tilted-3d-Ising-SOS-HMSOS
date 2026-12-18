-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityQuotientCumulant
public import TiltedIsing.Impl.RG.ReferenceDensityVertexLayout
public import TiltedIsing.Impl.RG.ReferenceDensityTorusCoefficient
import TiltedIsing.Impl.RG.ReferenceDensityCumulantReindex
import Mathlib.Tactic

/-! # Identification of the full-cell Fourier pairing with the polarized log -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem spatialDensity_commute
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (z : ReferenceUVSquareTorus L)
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    Commute (referenceDensitySpatialDensity L hL N ω z) F := by
  unfold referenceDensitySpatialDensity
  apply Commute.sum_left
  intro p _
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
  exact congrArg (referenceDensityTorusCharacter L p z • ·)
    (bilinearForm_commute _ F).eq

private theorem quotientWord_commute {r m : ℕ}
    (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin m → Bool)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) (i : Fin (r+m))
    (F : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    Commute (referenceDensityQuotientWord L hL N χ z i) F := by
  unfold referenceDensityQuotientWord
  split_ifs
  · exact (spatialDensity_commute L hL N _ _ F).mul_left
      (spatialDensity_commute L hL N _ _ F)
  · exact spatialDensity_commute L hL N _ _ F

/-- The complete product of Fourier source tests on the bare sites. -/
@[expose] noncomputable def referenceDensityBareCharacterTest
    {r m : ℕ} (L : ℝ) (p : Fin m → ℤ × ℤ)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) : ℂ :=
  ∏ i : Fin m, referenceDensityTorusCharacter L (-p i) (z (referenceUV_bareSource i))

/-- The potential on the bare quotient position slots, in UV order. -/
@[expose] noncomputable def referenceDensityBareQuotientPotential
    {r m : ℕ} {L : ℝ} (v : ReferenceUVSquareTorus L → ℂ)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) : ℂ :=
  ∏ i : Fin r, v (z (referenceUV_barePair i 0) - z (referenceUV_barePair i 1))

/-- Independent Haar integrations of the complete signed readout give
the connected cumulant of the actual finite Fourier vertices. -/
theorem referenceDensityFullCellPairing_eq_fourierCumulant_reflect
    {r m : ℕ} (L : ℝ) (hL : 0 < L) [Fact (0 < L)]
    (N : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) :
    let G := ReferenceUVSquareTorus L
    let E := gaussianCovarianceFunctional (referenceUV_bandCovariance L hL h (h+(n : ℤ)) N)
    (∫ z, (referenceDensityBareCharacterTest L p z * referenceDensityBareQuotientPotential v z) *
        referenceDensityQuotientCumulant L hL N h n χ z
        ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G))) =
      ((L : ℂ)^2)^m * firstSourceCumulantMultilinear (V := Fin r ⊕ₗ Fin m) E
        (Sum.elim (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1
          (fun q => ∫ z, v (-z) * referenceDensityTorusCharacter L q z))
          (fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j))) := by
  intro G E
  let e : (Fin r ⊕ₗ Fin m) ≃ Fin (r+m) := finSumFinEquiv
  let H := referenceDensityUnflattenVertices (G := G) (r := r) (m := m)
  let W := referenceDensityTestedVertex (r := r) L hL N (fun z => v (-z)) χ p
  let Sites := (i : Fin r ⊕ₗ Fin m) → ReferenceDensityVertexPositions G i
  let F (z : Sites) :=
    firstSourceCumulantMultilinear E (fun i => W i (z i))
  have heq (z : Fin (2*r+m) → G) : F (H z) =
      (referenceDensityBareCharacterTest L p z * referenceDensityBareQuotientPotential v z) *
        referenceDensityQuotientCumulant L hL N h n χ z := by
    let X := referenceDensityQuotientWord L hL N χ z
    let d : Fin r ⊕ₗ Fin m → ℂ :=
      Sum.elim (fun i => v (z (referenceUV_barePair i 0) - z (referenceUV_barePair i 1)))
        (fun j => referenceDensityTorusCharacter L (-p j) (z (referenceUV_bareSource j)))
    have hX : (fun i => W i (H z i)) = fun i => d i • X (e i) := by
      funext i
      change Fin r ⊕ Fin m at i
      cases i with
      | inl i =>
        let x := z (referenceUV_barePair i 0)
        let y := z (referenceUV_barePair i 1)
        change v (-(y - x)) • (referenceDensitySpatialDensity L hL N true y *
          referenceDensitySpatialDensity L hL N false x) =
          v (x - y) • referenceDensityQuotientWord L hL N χ z (i.castAdd m)
        rw [referenceDensityQuotientWord_interaction, neg_sub]
        apply congrArg (_ • ·)
        exact (spatialDensity_commute L hL N true _ _).eq
      | inr j =>
        change referenceDensityTorusCharacter L (-p j) (z (referenceUV_bareSource j)) •
          referenceDensitySpatialDensity L hL N (χ j) (z (referenceUV_bareSource j)) =
          referenceDensityTorusCharacter L (-p j) (z (referenceUV_bareSource j)) •
            referenceDensityQuotientWord L hL N χ z (j.natAdd r)
        rw [referenceDensityQuotientWord_source]
    have hprod : (∏ i, d i) =
        referenceDensityBareCharacterTest L p z * referenceDensityBareQuotientPotential v z := by
      change (∏ i : Fin r ⊕ Fin m, d i) = _
      rw [Fintype.prod_sum_type]
      exact mul_comm _ _
    change firstSourceCumulantMultilinear E (fun i => W i (H z i)) = _
    rw [hX, MultilinearMap.map_smul_univ, hprod, smul_eq_mul]
    have hc := referenceDensityCumulant_reindex_of_commute E X e.symm
      (fun i j => quotientWord_commute L hL N χ z i (X j))
    change _ * firstSourceCumulantMultilinear E (X ∘ e.symm.symm) =
      _ * firstSourceCumulantMultilinear E X
    rw [hc]
  have hp := referenceDensityUnflattenVertices_measurePreserving (volume : Measure G) r m
  have hmeas : Measurable F := by
    apply referenceDensityCumulant_measurable_of_coordinates (monomialBasis _)
    intro i j
    change Fin r ⊕ Fin m at i
    cases i with
    | inl i =>
      let f : G × G → ℂ := fun xy => v (-(xy.1 - xy.2)) *
        (monomialBasis _).coord j (referenceDensitySpatialDensity L hL N true xy.1 *
          referenceDensitySpatialDensity L hL N false xy.2)
      have hf : Continuous f :=
        (hv.comp (continuous_neg.comp (continuous_fst.sub continuous_snd))).mul
          (referenceDensitySpatialDensity_mul_linear_continuous L hL N true false _)
      have he : (fun x : Sites => (monomialBasis _).coord j (W (Sum.inl i) (x (Sum.inl i)))) =
          f ∘ (fun x : Sites => x (Sum.inl i)) := by
        funext x
        change (monomialBasis _).coord j (_ • _) = _
        rw [map_smul]
        rfl
      rw [he]
      exact hf.measurable.comp (measurable_pi_apply _)
    | inr i =>
      let f : G → ℂ := fun z => referenceDensityTorusCharacter L (-p i) z *
        (monomialBasis _).coord j (referenceDensitySpatialDensity L hL N (χ i) z)
      have hf : Continuous f := (referenceDensityTorusCharacter_continuous L (-p i)).mul
        (referenceDensitySpatialDensity_linear_continuous L hL N (χ i) _)
      have he : (fun x : Sites => (monomialBasis _).coord j (W (Sum.inr i) (x (Sum.inr i)))) =
          f ∘ (fun x : Sites => x (Sum.inr i)) := by
        funext x
        change (monomialBasis _).coord j (_ • _) = _
        rw [map_smul]
        rfl
      rw [he]
      exact hf.measurable.comp (measurable_pi_apply _)
  calc
    _ = ∫ z, F (H z) ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => (heq z).symm)
    _ = ∫ x, F x ∂Measure.pi (referenceDensityVertexMeasure (volume : Measure G)) :=
      (integral_map hp.aemeasurable hmeas.aestronglyMeasurable).symm.trans (by rw [hp.map_eq])
    _ = _ := referenceDensityTestedVertexCumulant_integral L hL N E (fun z => v (-z))
      (hv.comp continuous_neg) χ p

/-- The product-character full-cell pairing is precisely the polarized
Fourier log, with the source Haar areas and the interaction factorial. -/
theorem referenceDensityFullCellPairing_eq_polarizedCoefficient_reflect
    {r m : ℕ} (L : ℝ) (hL : 0 < L) [Fact (0 < L)]
    (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h+(n : ℤ) = N)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) :
    let G := ReferenceUVSquareTorus L
    let vHat := fun q => ∫ z, v (-z) * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    (∫ z, (referenceDensityBareCharacterTest L p z * referenceDensityBareQuotientPotential v z) *
        referenceDensityQuotientCumulant L hL N h n χ z
        ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G))) =
      (((L : ℂ)^2)^m * (r.factorial : ℂ)) *
        referenceDensityTorusPolarizedCoefficient L hL N vHat J r := by
  classical
  intro G vHat J
  let E := gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N)
  let X : Fin m ⊕ₗ Fin r → _ := Sum.elim
    (fun j => referenceDensityTorusSourceInsertion L hL N (J j))
    (fun _ => referenceDensityTorusInteraction L hL N 1 vHat)
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hX (i : Fin m ⊕ₗ Fin r) :
      GrassmannEven (X i) := by
    change Fin m ⊕ Fin r at i
    cases i with
    | inl i => exact (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N (J i)).1
    | inr i => exact (referenceDensityTorusInteraction_even_zeroScalar L hL N 1 vHat).1
  let e : (Fin m ⊕ₗ Fin r) ≃ (Fin r ⊕ₗ Fin m) := Equiv.sumComm _ _
  have hswap : (X ∘ e.symm) = Sum.elim
      (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1 vHat)
      (fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j)) := by
    funext i
    change Fin r ⊕ Fin m at i
    cases i with
    | inl i => rfl
    | inr j =>
      change referenceDensityTorusSourceInsertion L hL N (J j) = _
      simp [J, referenceDensityTorusSourceInsertion]
  have hf : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [referenceDensityFullCellPairing_eq_fourierCumulant_reflect L hL N h n v hv χ p,
    hupper, referenceDensityTorusGaussianExpectation_eq_band_of_lowerCutoff_zero L hL N h hIR,
    ← hswap]
  change _ * firstSourceCumulantMultilinear E (X ∘ e.symm) = _
  rw [referenceDensityCumulant_reindex_of_commute E X e
    (fun i j => (hX i).commute (X j))]
  change _ = (((L : ℂ)^2)^m * (r.factorial : ℂ)) *
    ((r.factorial : ℂ)⁻¹ * (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map X).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r))))
  rw [referenceDensityLog_apply E hE X]
  rw [mul_assoc, ← mul_assoc (r.factorial : ℂ), mul_inv_cancel₀ hf, one_mul]

/-- The even case of `referenceDensityFullCellPairing_eq_fourierCumulant_reflect`. -/
theorem referenceDensityFullCellPairing_eq_fourierCumulant
    {r m : ℕ} (L : ℝ) (hL : 0 < L) [Fact (0 < L)]
    (N : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (heven : ∀ z, v (-z) = v z) (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) :
    let G := ReferenceUVSquareTorus L
    let E := gaussianCovarianceFunctional (referenceUV_bandCovariance L hL h (h+(n : ℤ)) N)
    (∫ z, (referenceDensityBareCharacterTest L p z * referenceDensityBareQuotientPotential v z) *
        referenceDensityQuotientCumulant L hL N h n χ z
        ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G))) =
      ((L : ℂ)^2)^m * firstSourceCumulantMultilinear (V := Fin r ⊕ₗ Fin m) E
        (Sum.elim (fun _ : Fin r => referenceDensityTorusInteraction L hL N 1
          (fun q => ∫ z, v z * referenceDensityTorusCharacter L q z))
          (fun j => referenceDensityTorusDensityFourier L hL N (χ j) (p j))) := by
  have H := referenceDensityFullCellPairing_eq_fourierCumulant_reflect (r := r) L hL N h n v hv
    χ p
  simp only [heven] at H
  exact H

/-- The even case of `referenceDensityFullCellPairing_eq_polarizedCoefficient_reflect`. -/
theorem referenceDensityFullCellPairing_eq_polarizedCoefficient
    {r m : ℕ} (L : ℝ) (hL : 0 < L) [Fact (0 < L)]
    (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h+(n : ℤ) = N)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (heven : ∀ z, v (-z) = v z) (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) :
    let G := ReferenceUVSquareTorus L
    let vHat := fun q => ∫ z, v z * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    (∫ z, (referenceDensityBareCharacterTest L p z * referenceDensityBareQuotientPotential v z) *
        referenceDensityQuotientCumulant L hL N h n χ z
        ∂Measure.pi (fun _ : Fin (2*r+m) => (volume : Measure G))) =
      (((L : ℂ)^2)^m * (r.factorial : ℂ)) *
        referenceDensityTorusPolarizedCoefficient L hL N vHat J r := by
  have H := referenceDensityFullCellPairing_eq_polarizedCoefficient_reflect (r := r) L hL N h n
    hupper hIR v hv χ p
  simp only [heven] at H
  exact H

end TiltedIsing.Impl.RG
