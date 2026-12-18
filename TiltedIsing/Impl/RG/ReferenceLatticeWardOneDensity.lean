-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardPhysicalEvaluation
public import TiltedIsing.Impl.RG.DiracParityGaussian
import TiltedIsing.Impl.RG.SharpTwoEdgeWardOneDensity
import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSymmetry
import Mathlib.Tactic

/-! # One-density symmetry of the general-lattice Ward carrier -/

public section

open Classical PowerSeries TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- Mode weights `e_σ(k)` on every retained mode, of both chiralities. -/
@[expose] noncomputable def referenceLatticeWardTranslationWeight (D : ReferenceLatticeCarrierDatum) (σ : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode D))) : ℂ :=
  referenceDensityMomentumCharacter σ (referenceLatticeCarrierDecode D i).2.1

theorem referenceLatticeWardTranslation_densityFourier (D : ReferenceLatticeCarrierDatum) (σ : ℝ × ℝ)
    (ω : Bool) (p : ℤ × ℤ) :
    grassmannPairScaling (referenceLatticeWardTranslationWeight D σ)
        (referenceLatticeCarrierDensityFourier D ω p) =
      referenceDensityMomentumCharacter σ p • referenceLatticeCarrierDensityFourier D ω p := by
  unfold referenceLatticeCarrierDensityFourier bilinearForm
  simp only [map_sum, map_smul, grassmannPairScaling_pair, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  unfold referenceLatticeCarrierDensityMatrix
  dsimp only
  split_ifs with h
  · obtain ⟨-, -, hp⟩ := h
    have hμ : referenceLatticeWardTranslationWeight D σ i *
        (referenceLatticeWardTranslationWeight D σ j)⁻¹ =
          referenceDensityMomentumCharacter σ p := by
      unfold referenceLatticeWardTranslationWeight referenceDensityMomentumCharacter
      rw [← hp, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hμ]
    ring
  · simp

theorem referenceLatticeWardTranslation_interaction (D : ReferenceLatticeCarrierDatum) (σ : ℝ × ℝ)
    (g : ℂ) (vHat : ℤ × ℤ → ℂ) :
    grassmannPairScaling (referenceLatticeWardTranslationWeight D σ)
        (referenceLatticeCarrierInteraction D g vHat) =
      referenceLatticeCarrierInteraction D g vHat := by
  unfold referenceLatticeCarrierInteraction
  simp only [map_sum, map_smul, map_mul, referenceLatticeWardTranslation_densityFourier,
    smul_mul_smul_comm, referenceDensityMomentumCharacter_mul_neg, one_smul]

private theorem referenceLatticeCarrierWardGaussianKernel_inv_diagonal
    (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) :
    (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)⁻¹ =
      Matrix.diagonal (fun i => referenceLatticeCarrierGMT20WardModeCovariance P D vol
        (referenceLatticeCarrierDecode D i)) := by
  apply Matrix.inv_eq_left_inv
  unfold referenceLatticeCarrierGMT20WardGaussianKernel
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  funext i
  exact mul_inv_cancel₀ (referenceLatticeCarrierGMT20WardModeCovariance_ne_zero P D hvol _)

/-- The one-density moment `E(ρ_a(p) Vⁿ)` vanishes for `p ≠ 0`. -/
theorem referenceLatticeCarrierWardMoment_densityFourier_eq_zero_of_ne (P : GMT20WardTorusParameters) (D : ReferenceLatticeCarrierDatum)
    (vol : ℝ) (hvol : vol ≠ 0) (v : ℤ × ℤ → ℂ) (a : Bool) (p : ℤ × ℤ) (hp : p ≠ 0) (n : ℕ) :
    gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
        (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
        (referenceLatticeCarrierDensityFourier D a p *
          referenceLatticeCarrierInteraction D 1 v ^ n) = 0 := by
  let c := referenceLatticeCarrierGMT20WardModeCovariance P D vol ∘ referenceLatticeCarrierDecode D
  have hc : (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)⁻¹ =
      Matrix.diagonal c := by
    exact referenceLatticeCarrierWardGaussianKernel_inv_diagonal P D vol hvol
  set σ : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
  set V := referenceLatticeCarrierInteraction D 1 v
  have hx := mul_mem_pairHomogeneous (referenceLatticeCarrierDensityFourier_mem D a p)
    (pow_mem_pairHomogeneous (referenceLatticeCarrierInteraction_mem D 1
      v) n)
  have h := gaussianExpectation_pairScaling _ (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol) c hc
    (referenceLatticeWardTranslationWeight D σ)
    (fun i => referenceDensityMomentumCharacter_ne_zero _ _) hx
  rw [map_mul, map_pow, referenceLatticeWardTranslation_densityFourier,
    referenceLatticeWardTranslation_interaction, smul_mul_assoc,
    ← gaussianExpectationLinearMap_apply, map_smul, gaussianExpectationLinearMap_apply,
    smul_eq_mul] at h
  have hne : referenceDensityMomentumCharacter σ p ≠ 1 := by
    intro h1
    have hn := referenceDensityMomentumCharacter_norm σ p
    rw [h1, norm_one] at hn
    have hpos : 0 < (p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2 := by
      rcases p with ⟨p1, p2⟩
      have : p1 ≠ 0 ∨ p2 ≠ 0 := by
        by_cases h1 : p1 = 0
        · exact Or.inr fun h2 => hp (Prod.ext h1 h2)
        · exact Or.inl h1
      rcases this with h1 | h1
      · have : (0 : ℝ) < (p1 : ℝ) * p1 := mul_self_pos.mpr (by exact_mod_cast h1)
        nlinarith [mul_self_nonneg (p2 : ℝ)]
      · have : (0 : ℝ) < (p2 : ℝ) * p2 := mul_self_pos.mpr (by exact_mod_cast h1)
        nlinarith [mul_self_nonneg (p1 : ℝ)]
    have := Real.add_one_le_exp ((p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2)
    linarith
  have h2 : (referenceDensityMomentumCharacter σ p - 1) *
      gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
        (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
        (referenceLatticeCarrierDensityFourier D a p * V ^ n) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)

section Reversal

variable (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)

/-- Central inversion in the paired Grassmann coordinate enumeration. -/
@[expose] noncomputable def referenceLatticeWardFieldReversal :
    Equiv.Perm (Fin (Fintype.card (ReferenceLatticeCarrierFieldMode
      (referenceLatticeDatum χ B hB N)))) :=
  let e := referenceLatticeCarrierFieldModeEquiv (referenceLatticeDatum χ B hB N)
  (e.symm.trans (Equiv.prodCongr (Equiv.refl Bool)
    (referenceLatticeRetainedInversion χ B hB N))).trans e

private theorem referenceLatticeWardDecode_fieldReversal
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N)
      (referenceLatticeWardFieldReversal χ B hB N i) =
        ((referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).1,
          referenceLatticeRetainedInversion χ B hB N
            (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).2) := by
  let e := referenceLatticeCarrierFieldModeEquiv (referenceLatticeDatum χ B hB N)
  change e.symm (e ((e.symm i).1, referenceLatticeRetainedInversion χ B hB N (e.symm i).2)) = _
  exact e.symm_apply_apply _

/-- Central inversion combined with multiplication of both Grassmann fields by `i`. -/
@[expose] noncomputable def referenceLatticeWardReversalMap :=
  let r := referenceLatticeWardFieldReversal χ B hB N
  ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r)

end Reversal

private theorem referenceLatticeWardReversalMap_psiB (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    referenceLatticeWardReversalMap χ B hB N (psiB i) =
      Complex.I • psiB (referenceLatticeWardFieldReversal χ B hB N i) := by
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (blackVector i)) = _
  rw [ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap, LinearMap.smul_apply,
    gaussianGeneratorMap_black, map_smul]
  rfl

private theorem referenceLatticeWardReversalMap_psiW (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (i : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    referenceLatticeWardReversalMap χ B hB N (psiW i) =
      Complex.I • psiW (referenceLatticeWardFieldReversal χ B hB N i) := by
  change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (whiteVector i)) = _
  rw [ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap, LinearMap.smul_apply,
    gaussianGeneratorMap_white, map_smul]
  rfl

private theorem referenceLatticeWardReversalMap_pair (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (i j : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    referenceLatticeWardReversalMap χ B hB N (pair i j) =
      -pair (referenceLatticeWardFieldReversal χ B hB N i) (referenceLatticeWardFieldReversal χ B hB N j) := by
  unfold pair
  rw [map_mul, referenceLatticeWardReversalMap_psiB, referenceLatticeWardReversalMap_psiW,
    smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]

private theorem referenceLatticeWardDensityMatrix_reversal (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) (i j : Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    referenceLatticeCarrierDensityMatrix (referenceLatticeDatum χ B hB N) ω (-p) (referenceLatticeWardFieldReversal χ B hB N i)
        (referenceLatticeWardFieldReversal χ B hB N j) =
      referenceLatticeCarrierDensityMatrix (referenceLatticeDatum χ B hB N) ω p i j := by
  unfold referenceLatticeCarrierDensityMatrix
  dsimp only
  rw [referenceLatticeWardDecode_fieldReversal, referenceLatticeWardDecode_fieldReversal]
  let x : ℤ × ℤ := (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).2.val
  let y : ℤ × ℤ := (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) j).2.val
  have hdiff : (referenceLatticeInversion x).1 - (referenceLatticeInversion y).1 =
      -(x.1 - y.1) ∧ (referenceLatticeInversion x).2 - (referenceLatticeInversion y).2 =
      -(x.2 - y.2) := by
    change -x.1 - 1 - (-y.1 - 1) = -(x.1 - y.1) ∧
      -x.2 - 1 - (-y.2 - 1) = -(x.2 - y.2)
    constructor <;> ring
  change (if _ ∧ _ ∧ ((_ : ℤ), (_ : ℤ)) = -p then _ else _) = _
  congr 1
  apply propext
  simp only [show (referenceLatticeRetainedInversion χ B hB N
      (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) i).2).val =
        referenceLatticeInversion x from rfl,
    show (referenceLatticeRetainedInversion χ B hB N
      (referenceLatticeCarrierDecode (referenceLatticeDatum χ B hB N) j).2).val =
        referenceLatticeInversion y from rfl, hdiff.1, hdiff.2]
  have heq : (-(x.1 - y.1), -(x.2 - y.2)) = -((x.1 - y.1, x.2 - y.2) : ℤ × ℤ) := rfl
  rw [heq, neg_inj]

/-- **Reversal of a density mode**: `ρ_ω(p) ↦ -ρ_ω(-p)`. -/
theorem referenceLatticeWardReversalMap_densityFourier (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceLatticeWardReversalMap χ B hB N (referenceLatticeCarrierDensityFourier (referenceLatticeDatum χ B hB N) ω p) =
      -referenceLatticeCarrierDensityFourier (referenceLatticeDatum χ B hB N) ω (-p) := by
  set r := referenceLatticeWardFieldReversal χ B hB N
  let e := referenceLatticeWardFieldReversal χ B hB N
  unfold referenceLatticeCarrierDensityFourier bilinearForm
  simp only [map_sum, map_smul, referenceLatticeWardReversalMap_pair, smul_neg,
    Finset.sum_neg_distrib]
  congr 1
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  change referenceLatticeCarrierDensityMatrix (referenceLatticeDatum χ B hB N) ω (-p) (r i) (r j) • pair (r i) (r j) = _
  rw [referenceLatticeWardDensityMatrix_reversal]

theorem referenceLattice_neg_mem_differenceSet (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) {p : ℤ × ℤ}
    (hp : p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)) :
    -p ∈ referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N) := by
  obtain ⟨ij, -, rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_image.mpr ⟨(ij.2, ij.1), Finset.mem_univ _, ?_⟩
  ext <;> simp

/-- **Reversal fixes the interaction** (the sampled potential is even). -/
theorem referenceLatticeWardReversalMap_interaction (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (g : ℂ) (v : ℤ × ℤ → ℂ)
    (hv : ∀ p, v (-p) = v p) :
    referenceLatticeWardReversalMap χ B hB N
        (referenceLatticeCarrierInteraction (referenceLatticeDatum χ B hB N) g v) =
      referenceLatticeCarrierInteraction (referenceLatticeDatum χ B hB N) g v := by
  unfold referenceLatticeCarrierInteraction
  simp only [map_sum, map_smul, map_mul, referenceLatticeWardReversalMap_densityFourier,
    neg_mul_neg, neg_neg]
  refine Finset.sum_nbij' (fun p => -p) (fun p => -p)
    (fun p hp => referenceLattice_neg_mem_differenceSet χ B hB N hp)
    (fun p hp => referenceLattice_neg_mem_differenceSet χ B hB N hp)
    (fun p _ => neg_neg p) (fun p _ => neg_neg p) fun p _ => ?_
  rw [hv, neg_neg]

/-- The physical Ward Gaussian expectation is invariant under the scalar field reversal. -/
theorem referenceLatticeCarrierWardGaussian_reversal
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (vol : ℝ) (hvol : vol ≠ 0)
    (F : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum χ B hB N)))) :
    let D := referenceLatticeDatum χ B hB N
    gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
      (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol)
      (referenceLatticeWardReversalMap χ B hB N F) =
    gaussianExpectation (referenceLatticeCarrierGMT20WardGaussianKernel P D vol)
      (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol) F := by
  intro D
  let r := referenceLatticeWardFieldReversal χ B hB N
  let K := referenceLatticeCarrierGMT20WardGaussianKernel P D vol
  let c := referenceLatticeCarrierGMT20WardModeCovariance P D vol ∘ referenceLatticeCarrierDecode D
  have hK : K⁻¹.transpose = Matrix.diagonal c := by
    rw [show K⁻¹ = Matrix.diagonal c from
      referenceLatticeCarrierWardGaussianKernel_inv_diagonal P D vol hvol,
      Matrix.diagonal_transpose]
  have hodd (i j) : K⁻¹.transpose (r i) (r j) = -K⁻¹.transpose i j := by
    rw [hK]
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, c, Function.comp_apply, D, r]
      rw [referenceLatticeWardDecode_fieldReversal]
      unfold referenceLatticeCarrierGMT20WardModeCovariance
      change _ * referenceLatticeRawPropagatorMultiplier χ B N _
          (referenceLatticeInversion _) = -(_ * referenceLatticeRawPropagatorMultiplier χ B N _ _)
      rw [referenceLatticeRawPropagatorMultiplier_inversion, mul_neg]
    · rw [Matrix.diagonal_apply_ne _ (r.injective.ne hij), Matrix.diagonal_apply_ne _ hij, neg_zero]
  have h := diracParity_gaussian_reflection _ r hodd F
  rw [gaussianCovarianceFunctional_eq_gaussianExpectation _
    (referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol),
    gaussianExpectationLinearMap_apply, gaussianExpectationLinearMap_apply] at h
  exact h

/-- For an even potential, the coefficientwise one-density insertion vanishes on the
general-lattice carrier. Translation handles nonzero transfer and inversion handles zero. -/
theorem referenceLatticeWardTwoSourceSeries_singleton_eq_zero_of_even
    (P : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (vol : ℝ) (hvol : vol ≠ 0) (v : ℤ × ℤ → ℂ) (hv : ∀ p, v (-p) = v p)
    (J : Fin 2 → ReferenceDensityTorusSource) (i : Fin 2) (ω : Bool)
    (p : ℤ × ℤ) (hJ : J i = {⟨ω, p, 1⟩}) :
    referenceLatticeCarrierWardTwoSourceSeries P (referenceLatticeDatum χ B hB N)
      vol hvol v J {i} = 0 := by
  let D := referenceLatticeDatum χ B hB N
  let K := referenceLatticeCarrierGMT20WardGaussianKernel P D vol
  let hK := referenceLatticeCarrierGMT20WardGaussianKernel_det_ne_zero P D hvol
  let I := referenceLatticeCarrierInteraction D 1 v
  ext n
  have hmoment : gaussianExpectation K hK
      (referenceLatticeCarrierDensityFourier D ω p * I ^ n) = 0 := by
    by_cases hp : p = 0
    · subst p
      have h := referenceLatticeCarrierWardGaussian_reversal P χ B hB N vol hvol
        (referenceLatticeCarrierDensityFourier D ω 0 * I ^ n)
      dsimp only at h
      rw [map_mul, map_pow, referenceLatticeWardReversalMap_densityFourier,
        referenceLatticeWardReversalMap_interaction χ B hB N _ v hv, neg_zero, neg_mul,
        ← gaussianExpectationLinearMap_apply, map_neg, gaussianExpectationLinearMap_apply] at h
      linear_combination -h / 2
    · exact referenceLatticeCarrierWardMoment_densityFourier_eq_zero_of_ne P D vol hvol v ω p hp n
  simp only [referenceLatticeCarrierWardTwoSourceSeries, LinkedCluster.momentSeries,
    coeff_mk, map_zero, twoSourceEvenMoment, Finset.prod_singleton, Subalgebra.coe_mul,
    Subalgebra.coe_pow, gaussianExpectationLinearMap_apply]
  change _ * (_ * gaussianExpectation K hK
    (referenceLatticeCarrierSourceInsertion D (J i) * I ^ n)) = 0
  simp only [hJ, referenceLatticeCarrierSourceInsertion, Finset.sum_singleton, one_smul,
    hmoment, mul_zero]

end TiltedIsing.Impl.RG
