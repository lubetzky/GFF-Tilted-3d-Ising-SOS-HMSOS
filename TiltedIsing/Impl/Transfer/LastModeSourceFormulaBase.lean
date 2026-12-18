-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.OneInsertionRgActual
public import TiltedIsing.Impl.Transfer.WitnessLastModeNormalizationCancellation
public import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticBounds
public import TiltedIsing.Impl.RG.TorusFirstStepActualConvolution
public import TiltedIsing.Impl.RG.CoefficientRgStatementsFlowOutputs
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussian
public import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
import TiltedIsing.Impl.Transfer.WitnessLastModeBerezin
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction

/-! # Zero-source last-mode coefficient bounds -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers Grassmann
open scoped FirstSourceGaussianBanach

/-- The action bound follows from the separate bare and interaction bounds
in the zero-source last-mode formula (eq. (5.44) [`eq:last-mode-bounds`]). The identification
of these coefficients with the stopped flow is an additional obligation. -/
theorem lastMode_actionBound_of_sourceCoefficientBounds
    {T : RGTorusShape} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ}
    {Δ Z₀ : ℂ} {ρ : ℝ} (data : WitnessLastModeZeroSource T y Dk Δ Z₀ ρ)
    (aPlus aMinus uPlus uMinus v : ℂ) (A U : ℝ)
    (haction : data.action = (aPlus + uPlus) • pair (n := 2) 0 0 +
      (aMinus + uMinus) • pair (n := 2) 1 1 +
      v • (pair (n := 2) 0 0 * pair (n := 2) 1 1))
    (hp : ‖aPlus‖ ≤ A) (hm : ‖aMinus‖ ≤ A)
    (hu : ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ U) :
    ‖data.action‖ ≤ (A + U) * (‖pair (n := 2) 0 0‖ +
      ‖pair (n := 2) 1 1‖ + ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) := by
  have hup : ‖uPlus‖ ≤ U := by have := norm_nonneg uMinus; have := norm_nonneg v; linarith
  have hum : ‖uMinus‖ ≤ U := by have := norm_nonneg uPlus; have := norm_nonneg v; linarith
  have hv : ‖v‖ ≤ A + U := by
    have := norm_nonneg uPlus
    have := norm_nonneg uMinus
    have := norm_nonneg aPlus
    linarith
  exact oneInsertionRg_actionBound_of_coefficients data (aPlus + uPlus) (aMinus + uMinus) v
    (A + U) haction ((norm_add_le _ _).trans (add_le_add hp hup))
    ((norm_add_le _ _).trans (add_le_add hm hum)) hv

/-- The deleted smooth factors and the retained-mode Jacobian combine to
produce the source prefactor. This is the exact algebraic part of the
quadrature-normalization step (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]); identifying the raw
factor and bounding its logarithmic remainder are separate obligations. -/
theorem lastMode_prefactor_of_normalizationCancellation
    (history : FiniteTorusPrescribedHistory) (J N V : ℕ)
    (P Δ Dt ξ r : ℂ) (ρ : ℝ)
    (hξ : ‖ξ‖ = 1) (hr : ‖r‖ ≤ ρ)
    (hP : P = ξ * Complex.exp ((V : ℂ) * Δ) *
      ((∏ j ∈ Finset.range J, ((1 + history.z (j + 1)) ^ 2)⁻¹) *
        (history.Z J / (N : ℂ)) ^ 2) * Dt * Complex.exp r) :
    IsLastModePrefactor P N V Δ Dt ρ := by
  refine ⟨ξ, r, hξ, hr, ?_⟩
  rw [witnessLastMode_normalizationCancellation] at hP
  exact hP

/-- The source prefactor is nonzero whenever the scale and deleted
 determinant are nonzero (Proposition 5.37 [`prop:last-mode-source-formula`]). This uses the unnormalized
 formula and therefore does not require the retained eigenvalues to be nonzero. -/
theorem lastMode_prefactor_ne_zero_of_deletedDeterminant
    {P Δ Dt : ℂ} {N V : ℕ} {ρ : ℝ}
    (hN : N ≠ 0) (hDt : Dt ≠ 0) (hP : IsLastModePrefactor P N V Δ Dt ρ) :
    P ≠ 0 := by
  obtain ⟨ξ, r, hξ, _, rfl⟩ := hP
  have hξne : ξ ≠ 0 := by
    intro h
    simp [h] at hξ
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hξne
    (Complex.exp_ne_zero _)) (inv_ne_zero (pow_ne_zero _ hNc))) hDt)
    (Complex.exp_ne_zero _)

/-- For the actual dressed dispersion the determinant comparison supplies
the nonvanishing needed by the zero-source prefactor, uniformly in the
character and allowed shapes. This does not construct the stopped flow. -/
theorem lastMode_dressedPrefactor_ne_zero_of_zeroSource
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 < H) :
    ∃ N₀ : ℕ, ∀ (z : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (ρ : ℝ)
        (data : WitnessLastModeZeroSource T y
          (rgDressedFourierDispersion (F.physicalSetup z)) Δ Z₀ ρ),
      data.prefactor ≠ 0 := by
  obtain ⟨C, hC, N, hdet⟩ := oneInsertionRg_dressedDeletedDeterminant_of_actualZeros F H hH
  refine ⟨max N 1, ?_⟩
  intro z T hT hN y Δ Z₀ ρ data
  have hNpos : 0 < (T.scale : ℕ) := T.scale.pos
  have hbound := (hdet z T hT (le_trans (le_max_left N 1) hN) y Δ Z₀ ρ data).1
  have hS : 0 < C⁻¹ * ((T.scale : ℝ)^2 * Real.exp (rgTorusVolume T *
      dispersionPressure (rgDressedFourierDispersion (F.physicalSetup z)))) := by positivity
  have hDt : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion (F.physicalSetup z)) data.plusMode data.minusMode ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hbound
    linarith
  exact lastMode_prefactor_ne_zero_of_deletedDeterminant (Nat.ne_of_gt hNpos) hDt data.prefactor_formula

/-- The four-variable polynomial obtained by integrating all other modes in the actual
first-integrated zero-source integrand. The ordering and final field change are applied at
the polynomial level, and their inverse determinant is included in the normalization.
This exact unnormalized construction also applies at singular twists (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def lastModeStoppedPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) : Algebra 2 :=
  let n := Fintype.card (TorusFirstTreesSlowModeIndex T C y)
  let b := Pi.basisFun ℂ (Fin (2 * n))
  let factor := (torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
    firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
      (torusFirstStepConvolutionCutoff T C y)
  (factor * (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) •
    firstStepFastBerezinPartial m 2
      (cast (congrArg Algebra h) (ExteriorAlgebra.map e.toLinearMap
        (witnessZeroSourceOutput D β ξ T hT C y *
          bilinearExp n (torusFirstTreesActualSlowModeKernel C y))))

/-- Integrating the actual stopped polynomial reproduces the original zero-source
Berezin integral. This follows from finite Fubini and the linear Berezin change of
variables, with no invertibility assumption on the selected eigenvalues. -/
theorem lastModeStoppedPolynomial_berezin
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) :
    berezin 2 (lastModeStoppedPolynomial D β ξ T hT C y h e) =
      firstIntegratedInsertionBerezin D β ξ T hT C y 1 := by
  let n := Fintype.card (TorusFirstTreesSlowModeIndex T C y)
  let b := Pi.basisFun ℂ (Fin (2 * n))
  let d := (LinearMap.toMatrix b b e.toLinearMap).det
  let F := witnessZeroSourceOutput D β ξ T hT C y *
    bilinearExp n (torusFirstTreesActualSlowModeKernel C y)
  have hd : d ≠ 0 := by
    exact (LinearEquiv.isUnit_det e b b).ne_zero
  have hf := firstStepBerezin_fubini_after_two_equivs h (LinearEquiv.refl ℂ (GeneratorSpace n)) e F
  simp only [LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id, Matrix.det_one, mul_one,
    ExteriorAlgebra.map_id, AlgHom.id_apply] at hf
  unfold lastModeStoppedPolynomial firstIntegratedInsertionBerezin
  rw [map_smul, smul_eq_mul, mul_one, ← hf]
  change _ * d⁻¹ * (d * berezin n F) = _ * berezin n F
  rw [mul_assoc, ← mul_assoc d⁻¹, inv_mul_cancel₀ hd, one_mul]

/-- The scalar of the partial integral is the coefficient of the fast top
monomial, with the fast Berezin orientation. In the vacuum channel the
crossing sign is one because the retained monomial is empty. -/
private theorem lastMode_fastBerezin_scalar {m k : ℕ} (X : Algebra (m + k)) :
    grassmannScalarPart k (firstStepFastBerezinPartial m k X) =
      pairNormalization m *
        (monomialBasis (m + k)).coord (firstStepFastGeneratorCoordinates m k) X := by
  classical
  have heq : (grassmannScalarPart k).comp (firstStepFastBerezinPartial m k) =
      pairNormalization m •
        (monomialBasis (m + k)).coord (firstStepFastGeneratorCoordinates m k) := by
    apply (monomialBasis (m + k)).ext
    intro s
    rw [LinearMap.comp_apply, firstStepFastBerezinPartial, Module.Basis.constr_basis, map_sum]
    simp only [grassmannScalarPart, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single (∅ : Finset (Fin (2 * k)))]
    · by_cases hs : s = firstStepFastGeneratorCoordinates m k <;>
        simp [firstStepSlowGeneratorCoordinates, firstStepBerezinCrossingSign, hs]
    · intro t _ ht
      split <;> simp [Ne.symm ht]
    · simp
  exact LinearMap.congr_fun heq X

/-- Exact vacuum coefficient of the physical stopped polynomial
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). Only the monomial containing every discarded generator
and no retained generators contributes. -/
theorem lastModeStoppedPolynomial_scalar
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) :
    let n := Fintype.card (TorusFirstTreesSlowModeIndex T C y)
    let b := Pi.basisFun ℂ (Fin (2 * n))
    grassmannScalarPart 2 (lastModeStoppedPolynomial D β ξ T hT C y h e) =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
          (torusFirstStepConvolutionCutoff T C y) *
        (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) *
        (pairNormalization m *
          (monomialBasis (m + 2)).coord (firstStepFastGeneratorCoordinates m 2)
            (cast (congrArg Algebra h) (ExteriorAlgebra.map e.toLinearMap
              (witnessZeroSourceOutput D β ξ T hT C y *
                bilinearExp n (torusFirstTreesActualSlowModeKernel C y))))) := by
  simp only [lastModeStoppedPolynomial, map_smul, smul_eq_mul, lastMode_fastBerezin_scalar]

private theorem lastMode_fastIndex_eq (m k : ℕ) (i : Fin (2 * m)) :
    firstStepFastGeneratorEmbedding m k i = firstTreeOutputIndex (Fin.castAdd k) i := by
  have hdouble : 2 * m = m + m := by omega
  let j := i.cast hdouble
  apply Fin.ext
  change ((firstStepSplitGeneratorIndex m k).symm (.inl i)).val = _
  simp only [firstStepSplitGeneratorIndex, Equiv.symm_trans, Equiv.trans_apply,
    Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_symm]
  have cast_symm {a b : ℕ} (h : a = b) (x : Fin b) :
      (Equiv.cast (congrArg Fin h)).symm x = x.cast h.symm := by
    subst b
    rfl
  rw [cast_symm hdouble.symm, cast_symm (by omega : 2 * (m + k) = (m + k) + (m + k))]
  change ((finSumFinEquiv _) : Fin ((m + k) + (m + k))).val = _
  rcases h : (finSumFinEquiv.symm j : Fin m ⊕ Fin m) with a | a
  · have ha := congrArg Fin.val (congrArg finSumFinEquiv h)
    have hv : i.val = a.val := by simpa [j] using ha
    simp [firstStepPairSplitReindex, firstTreeOutputIndex, hv, a.isLt]
  · have ha := congrArg Fin.val (congrArg finSumFinEquiv h)
    have hv : i.val = a.val + m := by simpa [j] using ha
    have hnot : ¬ i.val < m := by omega
    simp [firstStepPairSplitReindex, firstTreeOutputIndex, hnot]
    omega

/-- Taking the vacuum coefficient after the partial Berezin integral is
the ordinary Berezin integral after setting every retained field to zero.
The order of the discarded black and white coordinates is preserved. -/
theorem lastMode_fastBerezin_scalar_eq_restrict {m k : ℕ} (X : Algebra (m + k)) :
    grassmannScalarPart k (firstStepFastBerezinPartial m k X) =
      berezin m (ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd k)) X) := by
  classical
  let f := OrderEmbedding.ofStrictMono (firstTreeOutputIndex (Fin.castAdd k : Fin m → Fin (m+k)))
    (firstTreeOutputIndex_strictMono _ (fun _ _ h => h))
  have hrestrict : firstTreeOrderedRestriction f = firstTreeOutputRestriction (Fin.castAdd k) := rfl
  have hsupport : (Finset.univ : Finset (Fin (2 * m))).image f =
      firstStepFastGeneratorCoordinates m k := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, firstStepFastGeneratorCoordinates,
      Finset.mem_map]
    simp only [lastMode_fastIndex_eq]
    rfl
  rw [lastMode_fastBerezin_scalar, ← hrestrict, berezin, LinearMap.smul_apply, smul_eq_mul]
  change _ = pairNormalization m * (monomialBasis m).coord Finset.univ
    (ExteriorAlgebra.map (firstTreeOrderedRestriction f) X)
  rw [firstTreeOrderedRestriction_coordinate, hsupport]

/-- The actual zero-source vacuum coefficient is an unnormalized integral
over the discarded modes alone. The input keeps the initial fast
normalizer, the inverse coordinate determinants and the actual slow
quadratic polynomial (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeStoppedPolynomial_scalar_eq_discardedBerezin
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) :
    let n := Fintype.card (TorusFirstTreesSlowModeIndex T C y)
    let b := Pi.basisFun ℂ (Fin (2 * n))
    grassmannScalarPart 2 (lastModeStoppedPolynomial D β ξ T hT C y h e) =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
          (torusFirstStepConvolutionCutoff T C y) *
        (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) *
        berezin m (ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
          (cast (congrArg Algebra h) (ExteriorAlgebra.map e.toLinearMap
            (witnessZeroSourceOutput D β ξ T hT C y *
              bilinearExp n (torusFirstTreesActualSlowModeKernel C y))))) := by
  simp only [lastModeStoppedPolynomial, map_smul, smul_eq_mul,
    lastMode_fastBerezin_scalar_eq_restrict]

/-- Transport an exterior polynomial to a carrier with the same dimension. -/
def lastModeCarrierCast {n d : ℕ} (h : n = d) : Algebra n →ₐ[ℂ] Algebra d :=
  h ▸ AlgHom.id ℂ (Algebra n)

private theorem lastModeCarrierCast_apply {n d : ℕ} (h : n = d) (X : Algebra n) :
    lastModeCarrierCast h X = cast (congrArg Algebra h) X := by
  cases h
  rfl

/-- Apply the stopping coordinates and then set the retained fields to
zero. This map keeps the discarded part of the physical slow polynomial. -/
noncomputable def lastModeDiscardedRestriction {n m : ℕ}
    (h : n = m + 2) (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n) :
    Algebra n →ₐ[ℂ] Algebra m :=
  (ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))).comp
    ((lastModeCarrierCast h).comp (ExteriorAlgebra.map e.toLinearMap))

private theorem lastModeDiscardedRestriction_bilinearExp {n m : ℕ}
    (h : n = m + 2) (e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n)
    (K : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (hK : lastModeDiscardedRestriction h e (bilinearForm n K) = bilinearForm m B) :
    lastModeDiscardedRestriction h e (bilinearExp n K) = bilinearExp m B := by
  rw [bilinearExp_eq_finiteExp B (d := n + 1) (by omega)]
  simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow, hK]

/-- Normalize the actual stopped vacuum after the moving quadratic
reorganization on the discarded modes (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]).
The input is the diagonal bare quadratic in the stopping coordinates and
the pointwise compensating-term identity there. Only the discarded dressed
symbols are inverted. The initial fast factor and both coordinate
determinants remain explicit. -/
theorem lastModeStoppedPolynomial_scalar_eq_dressedDiscardedGaussian_of_quadratic
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)))
    (μ dressed χ jet : Fin m → ℂ)
    (hχ : ∀ i, χ i ≠ 0) (hdressed : ∀ i, dressed i ≠ 0)
    (hjet : ∀ i, μ i - dressed i = χ i * jet i)
    (hbare : lastModeDiscardedRestriction h e
      (bilinearForm _ (torusFirstTreesActualSlowModeKernel C y)) =
      bilinearForm m (movingSlowQuadraticKernel μ χ)) :
    let n := Fintype.card (TorusFirstTreesSlowModeIndex T C y)
    let b := Pi.basisFun ℂ (Fin (2 * n))
    let K := movingSlowQuadraticKernel dressed χ
    let G := lastModeDiscardedRestriction h e (witnessZeroSourceOutput D β ξ T hT C y) *
      bilinearExp m (movingSlowJetKernel jet)
    grassmannScalarPart 2 (lastModeStoppedPolynomial D β ξ T hT C y h e) =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
        firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y)
          (torusFirstStepConvolutionCutoff T C y) *
        (LinearMap.toMatrix b b e.toLinearMap).det⁻¹) *
        ((∏ i, dressed i / χ i) * gaussianCovarianceFunctional K⁻¹.transpose G) := by
  intro n b K G
  have hdet : K.det ≠ 0 := by
    change (movingSlowQuadraticKernel dressed χ).det ≠ 0
    rw [movingSlowQuadraticKernel, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hdressed i) (hχ i)
  rw [lastModeStoppedPolynomial_scalar_eq_discardedBerezin]
  have hcast (X : Algebra n) :
      ExteriorAlgebra.map (firstTreeOutputRestriction (Fin.castAdd 2))
        (cast (congrArg Algebra h) (ExteriorAlgebra.map e.toLinearMap X)) =
        lastModeDiscardedRestriction h e X := by
    simp only [lastModeDiscardedRestriction, AlgHom.comp_apply, lastModeCarrierCast_apply]
  rw [hcast, map_mul, lastModeDiscardedRestriction_bilinearExp h e _ _ hbare,
    movingSlowGaussian_unnormalized_reorganization μ dressed χ jet hχ hjet,
    berezin_rewriting _ hdet, gaussianCovarianceFunctional_eq_gaussianExpectation _ hdet,
    gaussianExpectationLinearMap_apply]
  simp only [b, n, K, G, movingSlowQuadraticKernel, Matrix.det_diagonal]

/-- The first-step free factor and the discarded dressed slow determinant
give the dressed grid product with the retained modes removed. Each cutoff
value in the slow denominator cancels in the first-step factor. The
retained cutoff values are one, so they may be removed even when the
retained symbols vanish (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_fastNormalization_mul_deletedSlowProduct {n : ℕ}
    (μ dressed : Fin n → ℂ) (χ : Fin n → ℝ) (retained : Finset (Fin n))
    (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (hret : ∀ i ∈ retained, χ i = 1)
    (hfast : ∀ i, χ i = 0 → μ i = dressed i) :
    firstStepConvolutionNormalization μ χ *
        (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ retained, dressed i / (χ i : ℂ)) =
      ∏ i ∈ Finset.univ \ retained, dressed i := by
  classical
  let fast := Finset.univ.filter (fun i => χ i = 0)
  let slow := Finset.univ.filter (fun i => 0 < χ i) \ retained
  have hmid :
      (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i ∧ χ i < 1), (χ i : ℂ)) =
        ∏ i ∈ slow, (χ i : ℂ) := by
    apply Finset.prod_subset
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1⟩, ?_⟩
      exact fun hir => (ne_of_lt hi'.2) (hret i hir)
    · intro i hi hn
      have hip := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
      have hi1 : χ i = 1 := le_antisymm (hχ i).2
        (le_of_not_gt fun hil => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip, hil⟩))
      simp [hi1]
  have hfree : firstStepConvolutionNormalization μ χ =
      (∏ i ∈ fast, dressed i) * (∏ i ∈ slow, (χ i : ℂ)) := by
    unfold firstStepConvolutionNormalization
    rw [hmid]
    congr 1
    exact Finset.prod_congr rfl fun i hi => hfast i (Finset.mem_filter.mp hi).2
  have hdisj : Disjoint fast slow := by
    refine Finset.disjoint_left.mpr fun i hf hs => ?_
    have hp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
    rw [(Finset.mem_filter.mp hf).2] at hp
    exact (lt_irrefl 0) hp
  have hunion : fast ∪ slow = Finset.univ \ retained := by
    ext i
    simp only [fast, slow, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (hz | ⟨_, hir⟩)
      · intro hir
        rw [hret i hir] at hz
        exact one_ne_zero hz
      · exact hir
    · intro hir
      rcases lt_or_eq_of_le (hχ i).1 with hp | hz
      · exact Or.inr ⟨hp, hir⟩
      · exact Or.inl hz.symm
  rw [hfree, mul_assoc, ← Finset.prod_mul_distrib, ← hunion, Finset.prod_union hdisj]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hpos := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  have hne : (χ i : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  field_simp

/-- The actual shifted Fourier character determines a unique momentum. -/
theorem lastMode_actualMomentum_injective (T : RGTorusShape) (y : Fin 3 → ℂ) :
    Function.Injective (fun η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ =>
      rgFourierProjection (torusFirstStepActualModeMomentum y η)) := by
  intro η ψ h
  let Γ := torusFirstStepModePeriodLattice T
  let τ := torusFirstStepOrientationCharacter y
  let α (η : AddChar (HexCoord ⧸ Γ) ℂ) := infraredShiftedCharacter Γ τ η
  have hu (η : AddChar (HexCoord ⧸ Γ) ℂ) (x : HexCoord) : ‖α η x‖ = 1 := by
    simp only [α, τ, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      norm_mul, torusFirstStepOrientationCharacter_norm, η.norm_apply, mul_one]
  have phase {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
      (he : (z.arg : AddCircle (2 * Real.pi)) = (w.arg : AddCircle (2 * Real.pi))) : z = w := by
    have hc := congrArg (fun a : AddCircle (2 * Real.pi) => (AddCircle.toCircle a : ℂ)) he
    have hd : (2 * Real.pi) / (2 * Real.pi) = 1 := div_self (by positivity)
    rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk, hd, one_mul, one_mul,
      Circle.coe_exp, Circle.coe_exp] at hc
    have hz' : Complex.exp (z.arg * Complex.I) = z := by
      simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
    have hw' : Complex.exp (w.arg * Complex.I) = w := by
      simpa only [hw, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w
    exact hz'.symm.trans (hc.trans hw')
  have hfirst : α η (1, 0) = α ψ (1, 0) :=
    phase (hu η _) (hu ψ _) (by
      simpa only [α, τ, Γ, rgFourierProjection, torusFirstStepActualModeMomentum,
        Prod.fst_neg, infraredCharacterMomentum, neg_neg] using congrArg Prod.fst h)
  have hsecond : α η (0, 1) = α ψ (0, 1) :=
    phase (hu η _) (hu ψ _) (by
      simpa only [α, τ, Γ, rgFourierProjection, torusFirstStepActualModeMomentum,
        Prod.snd_neg, infraredCharacterMomentum, neg_neg] using congrArg Prod.snd h)
  have halpha : α η = α ψ := by
    ext x
    have hx : x = x.1 • ((1, 0) : HexCoord) + x.2 • ((0, 1) : HexCoord) := by ext <;> simp
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, hfirst, hsecond]
  apply AddChar.compAddMonoidHom_injective_left (QuotientAddGroup.mk' Γ)
    (QuotientAddGroup.mk'_surjective Γ)
  exact div_right_injective halpha

/-- The fast and discarded slow determinants multiply to the source's
deleted determinant on the actual shifted torus (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The moving cutoff is evaluated at the actual Fourier
momenta. Its plateau condition is required only at the retained modes. -/
theorem lastMode_actualFreeFactor_eq_deletedDeterminant_of_movingCutoff
    (T : RGTorusShape) (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
    (C : FirstIntegrationCutoff) (P : PhysicalDispersionSetup)
    (hμ : P.mu = kasteleynSymbol C.weights)
    (hprofile : ∀ q, 0 ≤ P.chi q)
    (iPlus iMinus : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let k i := torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm i)
    let χ := torusFirstStepConvolutionCutoff T C y
    let Dk := rgDressedFourierDispersion P
    (∀ i, χ i = physicalDispersionCutoff P (k i)) →
    χ iPlus = 1 → χ iMinus = 1 →
    firstStepConvolutionNormalization (torusFirstStepConvolutionSymbol T C y) χ *
        (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ {iPlus, iMinus},
          Dk (rgFourierProjection (k i)) / (χ i : ℂ)) =
      deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        Dk (rgFourierProjection (k iPlus)) (rgFourierProjection (k iMinus)) := by
  classical
  intro k χ Dk hcut hp hm
  let mode i := rgFourierProjection (k i)
  have hmode : Function.Injective mode :=
    (lastMode_actualMomentum_injective T y).comp (torusFirstStepCharacterModeIndex T).symm.injective
  have hgrid : Finset.univ.image mode =
      rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T y _
    · intro hx
      obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y x hx
      refine Finset.mem_image.mpr ⟨torusFirstStepCharacterModeIndex T η, Finset.mem_univ _, ?_⟩
      simpa only [mode, k, Equiv.symm_apply_apply, rgFourierProjection] using hη
  have hfast (i) (hi : χ i = 0) :
      torusFirstStepConvolutionSymbol T C y i = Dk (mode i) := by
    rw [torusFirstStepConvolutionSymbol, rgBerezinModeSymbol_eq_kasteleyn C.weights y hy.1 hy.2.1 hy.2.2]
    change kasteleynSymbol C.weights (k i) = rgDressedFourierDispersion P (rgFourierProjection (k i))
    rw [rgDressedFourierDispersion_projection,
      physicalDressedDispersion_eq_mu_of_cutoff_zero_of_nonneg P hprofile (k i) ((hcut i).symm.trans hi), hμ]
  have hret (i) (hi : i ∈ ({iPlus, iMinus} : Finset _)) : χ i = 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hp
    · exact hm
  change _ * (∏ i ∈ Finset.univ.filter (fun i => 0 < χ i) \ {iPlus, iMinus},
    (Dk ∘ mode) i / (χ i : ℂ)) = deletedDeterminant _ _ Dk (mode iPlus) (mode iMinus)
  rw [lastMode_fastNormalization_mul_deletedSlowProduct _ (Dk ∘ mode) χ {iPlus, iMinus}
    (fun i => C.chi_range (k i)) hret hfast]
  have hpair : ({iPlus, iMinus} : Finset _).image mode = {mode iPlus, mode iMinus} := by simp
  rw [deletedDeterminant, ← hgrid, ← hpair, ← Finset.image_sdiff _ _ hmode,
    Finset.prod_image (fun _ _ _ _ h => hmode h)]
  rfl

/-- The stopped polynomial integrates to the actual twisted zero-source
partition function. The cutoff carries the fixed liquid weights. -/
theorem lastModeStoppedPolynomial_berezin_eq_rgBerezin
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (hy : IsUnitTwist y) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y))) :
    berezin 2 (lastModeStoppedPolynomial D β ξ T hT C y h e) =
      rgBerezin D β hβ ξ hξ T hT C.weights y hy.1 (fun _ => 0) :=
  (lastModeStoppedPolynomial_berezin D β ξ T hT C y h e).trans
    (firstIntegratedInsertionBerezin_one_eq_rgBerezin D β hβ ξ hξ T hT C y hy)

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_exp_squareZero (A : Algebra 2) (hA : A * A = 0) :
    NormedSpace.exp A = 1 + A := by
  have h : A ^ 2 = 0 := by simpa only [pow_two] using hA
  rw [firstBulkNormedExp_eq_nilpotentExp A ⟨2, h⟩, IsNilpotent.exp_eq_sum h]
  simp [Finset.sum_range_succ]

set_option backward.isDefEq.respectTransparency false in
/-- In the translation-diagonal two-pair sector, the connected quartic
coefficient is the quartic partition coefficient less the product of the
quadratic coefficients (§5.5.2 [`sec:finite-volume-sources`]). This identity is polynomial and
does not use inverses of the quadratic coefficients. -/
theorem lastMode_exp_eq_of_coefficients (bPlus bMinus bBoth : ℂ) :
    NormedSpace.exp
        (bPlus • pair (n := 2) 0 0 + bMinus • pair (n := 2) 1 1 +
          (bBoth - bPlus * bMinus) • (pair (n := 2) 0 0 * pair (n := 2) 1 1)) =
      1 + bPlus • pair (n := 2) 0 0 + bMinus • pair (n := 2) 1 1 +
        bBoth • (pair (n := 2) 0 0 * pair (n := 2) 1 1) := by
  let Bp : Algebra 2 := pair 0 0
  let Bm : Algebra 2 := pair 1 1
  let B := Bp * Bm
  let v := bBoth - bPlus * bMinus
  have hp : Bp * Bp = 0 := by
    simpa only [Bp, pair, psiB, psiW, blackVector, whiteVector, pow_two] using
      generator_pair_sq_zero 2 (blackVector 0) (whiteVector 0)
  have hm : Bm * Bm = 0 := by
    simpa only [Bm, pair, psiB, psiW, blackVector, whiteVector, pow_two] using
      generator_pair_sq_zero 2 (blackVector 1) (whiteVector 1)
  have hc : Commute Bm Bp := pair_commute 1 1 Bp
  have hpB : Bp * B = 0 := by dsimp [B]; rw [← mul_assoc, hp, zero_mul]
  have hmB : Bm * B = 0 := by dsimp [B]; rw [← mul_assoc, hc.eq, mul_assoc, hm, mul_zero]
  have hBB : B * B = 0 := by change (Bp * Bm) * B = 0; rw [mul_assoc, hmB, mul_zero]
  have hquad := (hc.symm.smul_left bPlus).smul_right bMinus
  have hquart : Commute (bPlus • Bp + bMinus • Bm) (v • B) :=
    (((pair_commute (n := 2) 0 0 B).smul_left bPlus).add_left
      ((pair_commute (n := 2) 1 1 B).smul_left bMinus)).smul_right v
  have hs (z : ℂ) (U : Algebra 2) (hU : U * U = 0) : (z • U) * (z • U) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, hU, smul_zero, smul_zero]
  change NormedSpace.exp (bPlus • Bp + bMinus • Bm + v • B) =
    1 + bPlus • Bp + bMinus • Bm + bBoth • B
  let +nondep : NormedAlgebra ℚ (Algebra 2) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_add_of_commute hquart, NormedSpace.exp_add_of_commute hquad,
    lastMode_exp_squareZero _ (hs bPlus _ hp), lastMode_exp_squareZero _ (hs bMinus _ hm),
    lastMode_exp_squareZero _ (hs v _ hBB)]
  have hprod : (1 + bPlus • Bp) * (1 + bMinus • Bm) =
      1 + bPlus • Bp + bMinus • Bm + (bPlus * bMinus) • B := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, mul_comm bMinus bPlus, B]
    abel
  rw [hprod]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    hpB, hmB, hBB, smul_zero, add_zero]
  rw [add_assoc, ← add_smul, show bPlus * bMinus + v = bBoth by dsimp [v]; ring]

set_option backward.isDefEq.respectTransparency false in
/-- Read the first-integrated partition from a translation-diagonal
coefficient expansion of its actual two-mode polynomial. The quartic
coefficient of the connected action is obtained by subtracting the
disconnected product in the polynomial. -/
theorem lastModeStoppedPolynomial_readout_of_coefficients
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {m : ℕ}
    (h : Fintype.card (TorusFirstTreesSlowModeIndex T C y) = m + 2)
    (e : GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T C y)))
    (P bPlus bMinus bBoth : ℂ)
    (hcoeff : lastModeStoppedPolynomial D β ξ T hT C y h e =
      P • (1 + bPlus • pair (n := 2) 0 0 + bMinus • pair (n := 2) 1 1 +
        bBoth • (pair (n := 2) 0 0 * pair (n := 2) 1 1))) :
    firstIntegratedInsertionBerezin D β ξ T hT C y 1 =
      P * berezin 2 (NormedSpace.exp
        (bPlus • pair (n := 2) 0 0 + bMinus • pair (n := 2) 1 1 +
          (bBoth - bPlus * bMinus) • (pair (n := 2) 0 0 * pair (n := 2) 1 1))) := by
  rw [← lastModeStoppedPolynomial_berezin D β ξ T hT C y h e, hcoeff,
    lastMode_exp_eq_of_coefficients, map_smul, smul_eq_mul]

/-- A grid zero is always selected when minimizing the distance to that zero.
Therefore the product over the undeleted grid has no zero factor even when
the character is singular (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_deletedDeterminant_ne_zero_of_nearest
    {B : RGPeriodBasis} {θ : ℝ × ℝ} {Dk : FourierTorus → ℂ}
    {pp pm kp km : FourierTorus}
    (hz : ∀ k, Dk k = 0 ↔ k = pp ∨ k = pm)
    (hp : IsNearestRgMomentum B θ pp kp) (hm : IsNearestRgMomentum B θ pm km) :
    deletedDeterminant B θ Dk kp km ≠ 0 := by
  classical
  unfold deletedDeterminant
  refine Finset.prod_ne_zero_iff.mpr fun k hk hD => ?_
  obtain ⟨hg, hn⟩ := Finset.mem_sdiff.mp hk
  rcases (hz k).mp hD with h | h
  · have he : kp = k := by
      apply dist_le_zero.mp
      simpa [← h] using hp.2 k hg
    exact hn (by simp [he])
  · have he : km = k := by
      apply dist_le_zero.mp
      simpa [← h] using hm.2 k hg
    exact hn (by simp [he])

/-- The physical member of the matched bulk flow in the twisted setup
(Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). The infrared symbol, its centers and
differentials, and the physical dispersion are tied before choosing a torus. -/
structure LastModeMatchedDispersion (β : ℝ) (w : LiquidHoneycombWeights)
    (Dk : FourierTorus → ℂ) (dBeta : ℝ) where
  physical : PhysicalDispersionSetup
  infrared : AdaptedInfraredCutoffData
  κ : ℝ
  ρ : ℝ
  bulk : CoefficientRgMatchedBulkFlowOutput infrared κ ρ
  beta_eq : bulk.beta = β
  weights_eq : bulk.dispersionWeights = w
  decay_eq : bulk.dBeta = dBeta
  bare_eq : physical.mu = kasteleynSymbol w
  symbol_eq : Dk = rgDressedFourierDispersion physical
  infrared_symbol_eq : infrared.shell.D = physicalDressedDispersion physical
  outer_scale_eq : infraredScale infrared.shell 0 = physical.s0.val
  plus_eq : bulk.pPlus = physicalDispersionPlusCenter physical
  minus_eq : bulk.pMinus = physicalDispersionMinusCenter physical
  center_eq : infrared.shell.p 0 = bulk.pPlus ∧ infrared.shell.p 1 = bulk.pMinus
  differential_eq :
    bulk.dressedDifferential 0 = (physicalDispersionLinearCoefficient physical).1 ∧
    bulk.dressedDifferential 1 = (physicalDispersionLinearCoefficient physical).2
  linear_eq : linearDispersion infrared.shell 0 = physicalDispersionLinearPlus physical ∧
    linearDispersion infrared.shell 1 = physicalDispersionLinearMinus physical

/-- Prescribe the actual matched bulk coefficients on the torus as in Lemma 5.36 [`lem:finite-size-source-kernels`]. The local constant coefficient includes the factor `s_j`
from the dimensionless bulk coefficient. The scalar normalization follows
the matched bulk normalization, with the positive real field change. -/
noncomputable def LastModeMatchedDispersion.torusHistory
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) : FiniteTorusPrescribedHistory where
  nu j ω := (infraredScale M.infrared.shell j : ℂ) * (M.bulk.flow.action.localReadout j).nu ω
  z j := match j with
    | 0 => 0
    | k + 1 => (M.bulk.referenceNormalization (k + 1) : ℂ) /
        (M.bulk.referenceNormalization k : ℂ) - 1
  lambda j := (M.bulk.flow.action.localReadout j).quartic
  Z j := M.bulk.referenceNormalization j
  fieldScale j := Real.sqrt (M.bulk.referenceNormalization j / M.bulk.referenceNormalization (j + 1))
  Z_zero := by
    exact_mod_cast (show M.bulk.referenceNormalization 0 = 1 by
      rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero])
  Z_ne_zero j := by exact_mod_cast (M.bulk.referenceNormalization_pos j).ne'
  z_recursion j := by
    have hz : (M.bulk.referenceNormalization j : ℂ) ≠ 0 := by
      exact_mod_cast (M.bulk.referenceNormalization_pos j).ne'
    change (M.bulk.referenceNormalization (j + 1) : ℂ) =
      (M.bulk.referenceNormalization j : ℂ) *
        (1 + ((M.bulk.referenceNormalization (j + 1) : ℂ) /
          (M.bulk.referenceNormalization j : ℂ) - 1))
    field_simp
    ring
  fieldScale_sq j := by
    have hp := M.bulk.referenceNormalization_pos j
    have hq := M.bulk.referenceNormalization_pos (j + 1)
    have h : Real.sqrt (M.bulk.referenceNormalization j / M.bulk.referenceNormalization (j + 1)) ^ 2 *
        M.bulk.referenceNormalization (j + 1) = M.bulk.referenceNormalization j := by
      rw [Real.sq_sqrt (div_nonneg hp.le hq.le), div_mul_cancel₀ _ hq.ne']
    exact_mod_cast h

/-- The matched normalization-ratio estimate applies directly to the
prescribed torus history (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.torusHistory_ratio_bound
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j, ‖M.torusHistory.z (j + 1)‖ ≤ C * δ ^ 2 := by
  obtain ⟨C, hC, h⟩ := M.bulk.referenceNormalizationBound
  refine ⟨C, hC, fun j => ?_⟩
  change ‖(M.bulk.referenceNormalization (j + 1) : ℂ) /
    (M.bulk.referenceNormalization j : ℂ) - 1‖ ≤ C * δ ^ 2
  rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
  simpa only [M.decay_eq, Real.norm_eq_abs] using h j

/-- The final change from normalized Fourier coordinates to the retained
fields has Berezin Jacobian `(Z_J/N)^2` (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The field
multiplier is a square root of `N/Z_J` and there are four generators. -/
theorem LastModeMatchedDispersion.berezin_rescale
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (J : ℕ) (N t : ℂ) (hN : N ≠ 0)
    (ht : t ^ 2 = N / M.torusHistory.Z J) (X : Algebra 2) :
    (M.torusHistory.Z J / N) ^ 2 *
      berezin 2 (ExteriorAlgebra.map (t • LinearMap.id) X) = berezin 2 X := by
  rw [diracBerezin_map_linear, LinearMap.det_toMatrix, LinearMap.det_smul,
    LinearMap.det_id, show Module.finrank ℂ (GeneratorSpace 2) = 2 * 2 by
      simpa only [GeneratorSpace, Fintype.card_fin] using
        (Module.finrank_fintype_fun_eq_card (R := ℂ) (η := Fin (2 * 2))),
    mul_one]
  have hpow : t ^ (2 * 2) = (N / M.torusHistory.Z J) ^ 2 := by rw [pow_mul, ht]
  change (M.torusHistory.Z J / N) ^ 2 * (t ^ (2 * 2) * berezin 2 X) = _
  have hcancel : (M.torusHistory.Z J / N) * (N / M.torusHistory.Z J) = 1 := by
    field_simp [M.torusHistory.Z_ne_zero J, hN]
  rw [hpow, ← mul_assoc, ← mul_pow, hcancel, one_pow, one_mul]

/-- The bare coefficient in the last action, with the Taylor remainder evaluated
at the displacement from the matched Fermi point (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def lastModeBareCoefficient (P : PhysicalDispersionSetup) (N : ℕ)
    (ω : Fin 2) (q : ℝ × ℝ) (Z : ℂ) : ℂ :=
  let p := if ω = 0 then physicalDispersionPlusCenter P else physicalDispersionMinusCenter P
  let L := if ω = 0 then physicalDispersionLinearPlus P else physicalDispersionLinearMinus P
  (N : ℂ) * (L q + (physicalDressedDispersion P (p + q) - L q) / Z)

/-- The bare stopped coefficient uses the same local dispersion and
linearization as the matched infrared shells (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.bareCoefficient_eq_shell
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (N J : ℕ) (ω : Fin 2) (q : ℝ × ℝ) :
    lastModeBareCoefficient M.physical N ω q (M.torusHistory.Z J) =
      (N : ℂ) * (linearDispersion M.infrared.shell ω q +
        (localDispersion M.infrared.shell ω q - linearDispersion M.infrared.shell ω q) /
          M.torusHistory.Z J) := by
  by_cases hω : ω = 0
  · subst ω
    simp only [lastModeBareCoefficient, ite_true, localDispersion,
      M.infrared_symbol_eq, M.center_eq.1, M.plus_eq, M.linear_eq.1]
  · have h1 := Fin.eq_one_of_ne_zero ω hω
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [lastModeBareCoefficient, h1, ite_eq_right h10, localDispersion,
      M.infrared_symbol_eq, M.center_eq.2, M.minus_eq, M.linear_eq.2]

set_option backward.isDefEq.respectTransparency false in
/-- The last integral in the source formula is its quartic coefficient
(§5.5.2 [`sec:finite-volume-sources`]). Read it on the same datum used for the prefactor;
no division by the retained eigenvalues or the partition is needed. -/
theorem WitnessLastModeZeroSource.partition_eq_of_actionCoefficients
    {T : RGTorusShape} {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ}
    {Δ Z₀ : ℂ} {ρ : ℝ} (data : WitnessLastModeZeroSource T y Dk Δ Z₀ ρ)
    {ap am up um v : ℂ}
    (h : data.action = (ap + up) • pair (n := 2) 0 0 +
      (am + um) • pair (n := 2) 1 1 +
      v • (pair (n := 2) 0 0 * pair (n := 2) 1 1)) :
    Z₀ = data.prefactor * ((ap + up) * (am + um) + v) := by
  refine data.partition_formula.trans ?_
  rw [h, witnessLastMode_berezin_exp]

/-- The last scalar has a uniform bound when the two bare terms are
bounded and the sum of the interaction coefficients is at most the same
constant (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_scalarBound_of_coefficients
    {ap am up um v : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hp : ‖ap‖ ≤ C) (hm : ‖am‖ ≤ C)
    (hsmall : ‖up‖ + ‖um‖ + ‖v‖ ≤ C) :
    ‖(ap + up) * (am + um) + v‖ ≤ (2 * C) ^ 2 + C := by
  have hup : ‖up‖ ≤ C := by linarith [norm_nonneg um, norm_nonneg v]
  have hum : ‖um‖ ≤ C := by linarith [norm_nonneg up, norm_nonneg v]
  have hv : ‖v‖ ≤ C := by linarith [norm_nonneg up, norm_nonneg um]
  have hp' : ‖ap + up‖ ≤ 2 * C :=
    (norm_add_le _ _).trans (by linarith)
  have hm' : ‖am + um‖ ≤ 2 * C :=
    (norm_add_le _ _).trans (by linarith)
  calc
    _ ≤ ‖ap + up‖ * ‖am + um‖ + ‖v‖ := by
      simpa only [norm_mul] using norm_add_le ((ap + up) * (am + um)) v
    _ ≤ (2 * C) ^ 2 + C := by
      rw [pow_two]
      exact add_le_add (mul_le_mul hp' hm' (norm_nonneg _) (by positivity)) hv

/-- Fourier coordinates for the integration leaving the two nearest modes
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The coordinate change is specified on
both colors. In the target ordering the last two mode indices are the two
retained pairs. -/
structure LastModeStoppedCoordinates (T : RGTorusShape) (y : Fin 3 → ℂ) where
  cutoff : FirstIntegrationCutoff
  integratedCount : ℕ
  card_eq : Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y) = integratedCount + 2
  selected : Fin 2 → TorusFirstTreesSlowModeIndex T cutoff y
  transform :
    GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (TorusFirstTreesSlowModeIndex T cutoff y))
  J : ℕ
  q : Fin 2 → ℝ × ℝ
  scale : ℂ

/-- Convert the black `1/V_N` and white `1` Fourier coefficients to
the common orthonormal convention of the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
noncomputable def lastModeFourierNormalization (T : RGTorusShape) : ℂ :=
  Real.sqrt (Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) : ℝ)

private theorem lastMode_colorCoordinates_black {n : ℕ} (i : Fin n) :
    torusFirstStepGeneratorColorEquiv n (blackVector i) = (Pi.single i 1, 0) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff]
  · simp [torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff,
      show n + j.val ≠ i.val by omega]

private theorem lastMode_colorCoordinates_white {n : ℕ} (i : Fin n) :
    torusFirstStepGeneratorColorEquiv n (whiteVector i) = (0, Pi.single i 1) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff,
      show j.val ≠ n + i.val by omega]
  · simp [torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff]

private theorem lastMode_reindex_single {n : ℕ} (perm : Fin n ≃ Fin n) (i : Fin n) :
    torusFirstStepFunctionReindex perm (Pi.single i (1 : ℂ)) = Pi.single (perm i) 1 := by
  classical
  funext j
  change (Pi.single i (1 : ℂ) : Fin n → ℂ) (perm.symm j) =
    (Pi.single (perm i) (1 : ℂ) : Fin n → ℂ) j
  by_cases h : perm i = j
  · subst j
    rw [Equiv.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
  · have hi : perm.symm j ≠ i := fun he => h (perm.symm_apply_eq.mp he).symm
    simp only [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm h)]

/-- Reindex the two colours together and rescale each colour's fields. -/
noncomputable def lastMode_generatorChange {n : ℕ} (perm : Fin n ≃ Fin n)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n :=
  let color := torusFirstStepGeneratorColorEquiv n
  let reindex := torusFirstStepFunctionReindex perm
  let black := reindex.trans (torusFirstStepScalarFunctionEquiv a ha)
  let white := reindex.trans (torusFirstStepScalarFunctionEquiv b hb)
  color.trans ((black.prodCongr white).trans color.symm)

/-- The common permutation and the separate colour scales on basis generators. -/
theorem lastMode_generatorChange_spec {n : ℕ} (perm : Fin n ≃ Fin n)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin n) :
    lastMode_generatorChange perm a b ha hb (blackVector i) = a • blackVector (perm i) ∧
    lastMode_generatorChange perm a b ha hb (whiteVector i) = b • whiteVector (perm i) := by
  let color := torusFirstStepGeneratorColorEquiv n
  constructor <;> apply color.injective <;>
    simp only [color, lastMode_generatorChange, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      lastMode_colorCoordinates_black, lastMode_colorCoordinates_white,
      lastMode_reindex_single, torusFirstStepScalarFunctionEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, map_zero, map_smul, LinearEquiv.apply_symm_apply,
      Prod.smul_mk, smul_zero]

/-- Move the two selected slow modes to the final slots in both colors
and implement the field change by a nonzero scalar (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The ordering of the integrated complement is immaterial
to finite Fubini. -/
theorem exists_lastModeStoppedCoordinates_with_permutation
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cutoff : FirstIntegrationCutoff)
    (selected : Fin 2 → TorusFirstTreesSlowModeIndex T cutoff y)
    (hselected : Function.Injective selected)
    (J : ℕ) (q : Fin 2 → ℝ × ℝ) (t : ℂ) (ht : t ≠ 0) :
    ∃ S : LastModeStoppedCoordinates T y,
      S.cutoff = cutoff ∧
        (∀ ω, (S.selected ω).val = (selected ω).val) ∧
        S.J = J ∧ S.q = q ∧ S.scale = t ∧
        (∀ ω : Fin 2,
          let i := Fintype.equivFin (TorusFirstTreesSlowModeIndex T S.cutoff y) (S.selected ω)
          let j := Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω)
          S.transform (blackVector i) = (lastModeFourierNormalization T * S.scale) • blackVector j ∧
          S.transform (whiteVector i) = (S.scale / lastModeFourierNormalization T) • whiteVector j)
        ∧ ∃ perm : Equiv.Perm (Fin
            (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))),
          (∀ ω : Fin 2,
            perm (Fintype.equivFin _ (S.selected ω)) =
              Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω)) ∧
          ∀ i,
            S.transform (blackVector i) =
              (lastModeFourierNormalization T * S.scale) • blackVector (perm i) ∧
            S.transform (whiteVector i) =
              (S.scale / lastModeFourierNormalization T) • whiteVector (perm i) := by
  classical
  let Slow := TorusFirstTreesSlowModeIndex T cutoff y
  let rest := {i : Slow // i ∉ Set.range selected}
  let m := Fintype.card rest
  let order : Fin m ⊕ Fin 2 ≃ Slow :=
    ((Fintype.equivFin rest).symm.sumCongr (Equiv.ofInjective selected hselected)).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range selected)))
  have hcard : Fintype.card Slow = m + 2 := by
    rw [← Fintype.card_congr order, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  let n := Fintype.card Slow
  let perm : Fin n ≃ Fin n := (Fintype.equivFin Slow).symm.trans
    (order.symm.trans (finSumFinEquiv.trans (finCongr hcard.symm)))
  have hperm (ω : Fin 2) :
      perm (Fintype.equivFin Slow (selected ω)) = Fin.cast hcard.symm (Fin.natAdd m ω) := by
    have ho : order (Sum.inr ω) = selected ω := rfl
    have hor := order.symm_apply_eq.mpr ho.symm
    simpa [perm, finCongr, finSumFinEquiv_apply_right] using
      congrArg (fun z => Fin.cast hcard.symm (finSumFinEquiv z)) hor
  have hvol : (0 : ℝ) < Fintype.card (HexCoord ⧸ torusFirstStepModePeriodLattice T) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnorm : lastModeFourierNormalization T ≠ 0 := by
    unfold lastModeFourierNormalization
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hvol).ne'
  let a := lastModeFourierNormalization T * t
  let b := t / lastModeFourierNormalization T
  let e := lastMode_generatorChange perm a b (mul_ne_zero hnorm ht) (div_ne_zero ht hnorm)
  refine ⟨⟨cutoff, m, hcard, selected, e, J, q, t⟩, rfl, fun _ => rfl, rfl, rfl, rfl, ?_⟩
  have hs := lastMode_generatorChange_spec perm a b (mul_ne_zero hnorm ht) (div_ne_zero ht hnorm)
  refine ⟨?_, perm, hperm, hs⟩
  intro ω i j
  have hij : perm i = j := hperm ω
  simpa only [hij] using hs i

/-- Stopping coordinates with the retained-generator readout. -/
theorem exists_lastModeStoppedCoordinates_of_selected
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cutoff : FirstIntegrationCutoff)
    (selected : Fin 2 → TorusFirstTreesSlowModeIndex T cutoff y)
    (hselected : Function.Injective selected)
    (J : ℕ) (q : Fin 2 → ℝ × ℝ) (t : ℂ) (ht : t ≠ 0) :
    ∃ S : LastModeStoppedCoordinates T y,
      S.cutoff = cutoff ∧
        (∀ ω, (S.selected ω).val = (selected ω).val) ∧
        S.J = J ∧ S.q = q ∧ S.scale = t ∧
        ∀ ω : Fin 2,
          let i := Fintype.equivFin (TorusFirstTreesSlowModeIndex T S.cutoff y) (S.selected ω)
          let j := Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω)
          S.transform (blackVector i) = (lastModeFourierNormalization T * S.scale) • blackVector j ∧
          S.transform (whiteVector i) = (S.scale / lastModeFourierNormalization T) • whiteVector j := by
  obtain ⟨S, hC, hselected', hJ, hq, ht', hret, _⟩ :=
    exists_lastModeStoppedCoordinates_with_permutation T y cutoff selected hselected J q t ht
  exact ⟨S, hC, hselected', hJ, hq, ht', hret⟩

/-- The physical momentum of a retained index in the actual first-step carrier. -/
noncomputable def LastModeStoppedCoordinates.mode
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (ω : Fin 2) : FourierTorus :=
  rgFourierProjection (torusFirstStepActualModeMomentum y
    ((torusFirstStepCharacterModeIndex T).symm (S.selected ω).val))

/-- A selected point of the physical grid is an actual slow index when
its Fourier representative has positive cutoff. This identifies the
shifted-grid choice with the Fourier carrier of the first convolution,
including at a singular twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem exists_lastModeSlowIndex_of_grid
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cutoff : FirstIntegrationCutoff) (k : FourierTorus)
    (hgrid : k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y))
    (hpositive : ∀ q ∈ momentumSquare, rgFourierProjection q = k → 0 < cutoff.chi q) :
    ∃ i : TorusFirstTreesSlowModeIndex T cutoff y,
      rgFourierProjection (torusFirstStepActualModeMomentum y
        ((torusFirstStepCharacterModeIndex T).symm i.val)) = k := by
  obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y k hgrid
  let i := torusFirstStepCharacterModeIndex T η
  have hp : 0 < torusFirstStepActualModeCutoff cutoff y η :=
    hpositive _ (torusFirstStepActualModeMomentum_mem y η) hη
  have hi : 0 < torusFirstStepActualModeCutoff cutoff y
      ((torusFirstStepCharacterModeIndex T).symm i) := by
    simpa only [i, Equiv.symm_apply_apply] using hp
  exact ⟨⟨i, hi⟩, by simpa only [i, Equiv.symm_apply_apply, rgFourierProjection] using hη⟩

/-- The retained actual Fourier index and its inverse character in the
matched flavour grid describe the same physical momentum. This fixes the
orientation for comparing the stopped polynomial with the projected
shell history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeStoppedCoordinates.flavourMomentum_eq_mode
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin 2) :
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let η := (torusFirstStepCharacterModeIndex T).symm (S.selected ω).val
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ) (ω, η⁻¹)
    rgFourierProjection (p ω + q) = S.mode ω := by
  exact witnessLastMode_flavourMomentum_eq_actual T y p ω
    ((torusFirstStepCharacterModeIndex T).symm (S.selected ω).val)

set_option backward.isDefEq.respectTransparency false in
/-- Conditional assembly of the zero-source readout from the raw stopped
normalization and the actual first-integrated partition function. The
selected modes, stopped action, and partition identity remain inputs; this
does not prove the source proposition or construct the stopped history.
The normalization cancellation is the step in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem lastMode_actualReadout_of_rawNormalization
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (cutOf : RgCutoffFamily Ξ) (β : ℝ) (ξ₀ : Ξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (Dk : FourierTorus → ℂ) (Δ : ℂ) (ρ : ℝ)
    (pPlus pMinus kPlus kMinus : FourierTorus)
    (hzeros : ∀ k, Dk k = 0 ↔ k = pPlus ∨ k = pMinus)
    (hplus : IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) pPlus kPlus)
    (hminus : IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) pMinus kMinus)
    (hkm : kPlus ≠ kMinus)
    (history : FiniteTorusPrescribedHistory) (J : ℕ)
    (P phase remainder : ℂ) (action : Algebra 2)
    (aPlus aMinus uPlus uMinus v : ℂ) (A U : ℝ)
    (hphase : ‖phase‖ = 1) (hr : ‖remainder‖ ≤ ρ)
    (hP : P = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      ((∏ j ∈ Finset.range J, ((1 + history.z (j + 1)) ^ 2)⁻¹) *
        (history.Z J / (T.scale : ℂ)) ^ 2) *
      deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        Dk kPlus kMinus * Complex.exp remainder)
    (hDt : deletedDeterminant (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) Dk kPlus kMinus ≠ 0)
    (haction : action = (aPlus + uPlus) • pair (n := 2) 0 0 +
      (aMinus + uMinus) • pair (n := 2) 1 1 +
      v • (pair (n := 2) 0 0 * pair (n := 2) 1 1))
    (hp : ‖aPlus‖ ≤ A) (hm : ‖aMinus‖ ≤ A)
    (hu : ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ U)
    (hpartition : firstIntegratedInsertionBerezin D β ξ₀ T hT
      (cutOf β ξ₀ T w y).cutoff y 1 = P * berezin 2 (NormedSpace.exp action)) :
    ∃ data : WitnessLastModeZeroSource T y Dk Δ
      (firstIntegratedInsertionBerezin D β ξ₀ T hT (cutOf β ξ₀ T w y).cutoff y 1) ρ,
      data.prefactor ≠ 0 ∧
      ‖data.action‖ ≤ (A + U) * (‖pair (n := 2) 0 0‖ +
        ‖pair (n := 2) 1 1‖ + ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) := by
  have hnorm := lastMode_prefactor_of_normalizationCancellation history J T.scale
    (rgTorusVolume T) P Δ
    (deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      Dk kPlus kMinus) phase remainder ρ hphase hr hP
  let data : WitnessLastModeZeroSource T y Dk Δ
      (firstIntegratedInsertionBerezin D β ξ₀ T hT (cutOf β ξ₀ T w y).cutoff y 1) ρ :=
    ⟨pPlus, pMinus, hzeros, kPlus, kMinus, hplus, hminus, hkm, P, action,
      ⟨aPlus + uPlus, aMinus + uMinus, v, haction⟩, hnorm, hpartition⟩
  refine ⟨data, ?_, ?_⟩
  · exact lastMode_prefactor_ne_zero_of_deletedDeterminant (Nat.ne_of_gt T.scale.pos) hDt hnorm
  · exact lastMode_actionBound_of_sourceCoefficientBounds data aPlus aMinus uPlus uMinus v
      A U haction hp hm hu

/-- A uniform action bound from the bare coefficient estimates on a fixed
dressed family and bounds on the three connected coefficients. -/
theorem lastMode_actionBound_of_dressedCoefficients
    (F : DressedDispersionSourceExactZeroFamily) (H E η : ℝ)
    (hH : 0 < H) (hη : η < 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ,
    ∀ (z : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
    ∀ (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (ρ U : ℝ)
      (data : WitnessLastModeZeroSource T y
        (rgDressedFourierDispersion (F.physicalSetup z)) Δ Z₀ ρ),
    data.plusZero = rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z)) →
    data.minusZero = rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z)) →
    ∀ (qp qm : ℝ × ℝ) (Z up um v : ℂ),
    rgFourierProjection (physicalDispersionPlusCenter (F.physicalSetup z) + qp) = data.plusMode →
    ‖qp‖ = dist data.plusMode data.plusZero →
    rgFourierProjection (physicalDispersionMinusCenter (F.physicalSetup z) + qm) = data.minusMode →
    ‖qm‖ = dist data.minusMode data.minusZero →
    ‖Z⁻¹ - 1‖ ≤ E * (T.scale : ℝ) ^ η →
    (let P := F.physicalSetup z
     let ap := (T.scale : ℂ) * (physicalDispersionLinearPlus P qp +
       (physicalDressedDispersion P (physicalDispersionPlusCenter P + qp) -
         physicalDispersionLinearPlus P qp) / Z)
     let am := (T.scale : ℂ) * (physicalDispersionLinearMinus P qm +
       (physicalDressedDispersion P (physicalDispersionMinusCenter P + qm) -
         physicalDispersionLinearMinus P qm) / Z)
     data.action = (ap + up) • pair (n := 2) 0 0 +
       (am + um) • pair (n := 2) 1 1 + v • (pair (n := 2) 0 0 * pair (n := 2) 1 1)) →
    ‖up‖ + ‖um‖ + ‖v‖ ≤ U →
    ‖data.action‖ ≤ (A + U) * (‖pair (n := 2) 0 0‖ +
      ‖pair (n := 2) 1 1‖ + ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) := by
  obtain ⟨g, A, hg, hA, N₀, hb⟩ := witnessLastMode_dressedQuadraticBounds_of_waveFunction F H E η hH hη
  refine ⟨A, hA, N₀, ?_⟩
  intro z T hshape hN y Δ Z₀ ρ U data hp hm qp qm Z up um v hqp hqpn hqm hqmn hZ ha hu
  have hplus := (hb z T hshape hN (rgKasteleynModeShift T y) data.plusMode true
    (hp ▸ data.plusMode_nearest) qp hqp (by simpa [hp] using hqpn) Z hZ).1
  have hminus := (hb z T hshape hN (rgKasteleynModeShift T y) data.minusMode false
    (hm ▸ data.minusMode_nearest) qm hqm (by simpa [hm] using hqmn) Z hZ).1
  exact lastMode_actionBound_of_sourceCoefficientBounds data _ _ up um v A U ha hplus hminus hu

end TiltedIsing.Impl.Transfer
