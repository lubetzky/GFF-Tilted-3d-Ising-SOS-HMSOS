-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistAssembly
public import TiltedIsing.Impl.RG.TorusFirstTreesActualConvolution
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Gaussian convolution of the actual torus Berezin polynomial at singular twists

The fast copy contains the modes with cutoff less than one, and the slow copy contains the
modes with positive cutoff (see the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- The fast mode carrier for convolution, including the intermediate-cutoff modes. -/
abbrev FirstStepConvolutionFast {n : ℕ} (χ : Fin n → ℝ) := {i : Fin n // χ i < 1}

/-- The slow mode carrier for convolution, including the zero-symbol modes. -/
abbrev FirstStepConvolutionSlow {n : ℕ} (χ : Fin n → ℝ) := {i : Fin n // 0 < χ i}

/-- Identify the two numbered blocks with their original mode indices. The two copies of each
intermediate mode are kept distinct in the domain. -/
noncomputable def firstStepConvolutionMode {n : ℕ} (χ : Fin n → ℝ) :
    Fin (Fintype.card (FirstStepConvolutionFast χ) +
      Fintype.card (FirstStepConvolutionSlow χ)) → Fin n :=
  Sum.elim (fun j => ((Fintype.equivFin (FirstStepConvolutionFast χ)).symm j).val)
    (fun j => ((Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j).val) ∘
    finSumFinEquiv.symm

/-- The colour-preserving field substitution on exactly the fast and slow carriers. -/
noncomputable def firstStepConvolutionSubstitution {n : ℕ} (χ : Fin n → ℝ) :
    Algebra n →ₐ[ℂ] Algebra
      (Fintype.card (FirstStepConvolutionFast χ) + Fintype.card (FirstStepConvolutionSlow χ)) :=
  ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
    (fun i j => if firstStepConvolutionMode χ j = i then 1 else 0)
    (fun i j => if firstStepConvolutionMode χ j = i then 1 else 0))

/-- Each generator goes to the sum of its copies, with each missing endpoint copy represented
by an empty sum. The formula applies independently to the black and white generators. -/
theorem firstStepConvolutionSubstitution_generators {n : ℕ} (χ : Fin n → ℝ) (i : Fin n) :
    firstStepConvolutionSubstitution χ (psiB i) =
      ∑ j with firstStepConvolutionMode χ j = i, psiB j ∧
    firstStepConvolutionSubstitution χ (psiW i) =
      ∑ j with firstStepConvolutionMode χ j = i, psiW j := by
  constructor
  · change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (blackVector i)) = _
    rw [ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_black, map_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : firstStepConvolutionMode χ j = i <;> simp [h, psiB, blackVector]
  · change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ (whiteVector i)) = _
    rw [ExteriorAlgebra.map_apply_ι, firstStepGaussianLinearGeneratorMap_white, map_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : firstStepConvolutionMode χ j = i <;> simp [h, psiW, whiteVector]

/-- The diagonal quadratic kernel and the cutoff on the same actual Fourier coordinates. -/
noncomputable def torusFirstStepConvolutionSymbol (T : RGTorusShape)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ :=
  fun i => rgBerezinModeSymbol C.weights y ((torusFirstStepCharacterModeIndex T).symm i)

/-- The cutoff evaluated on the actual Fourier coordinates. -/
noncomputable def torusFirstStepConvolutionCutoff (T : RGTorusShape)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℝ :=
  fun i => torusFirstStepActualModeCutoff C y ((torusFirstStepCharacterModeIndex T).symm i)

/-- Applying a colour-linear substitution to a diagonal quadratic form replaces each
black-white pair by the product of its substituted generators. -/
theorem firstStepConvolutionSubstitution_diagonal {n : ℕ} (χ : Fin n → ℝ) (μ : Fin n → ℂ) :
    firstStepConvolutionSubstitution χ (bilinearForm n (Matrix.diagonal μ)) =
      ∑ i, μ i •
        ((∑ j with firstStepConvolutionMode χ j = i, psiB j) *
          (∑ j with firstStepConvolutionMode χ j = i, psiW j)) := by
  simp only [bilinearForm, map_sum, map_smul, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, pair, map_mul,
    (firstStepConvolutionSubstitution_generators χ _).1,
    (firstStepConvolutionSubstitution_generators χ _).2]

private theorem map_bilinearExp {n m : ℕ} (f : Algebra n →ₐ[ℂ] Algebra m)
    (K : Matrix (Fin n) (Fin n) ℂ) :
    f (bilinearExp n K) = IsNilpotent.exp (f (bilinearForm n K)) := by
  rw [← IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero K⟩ f]
  congr 1
  rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
  unfold bilinearExp finiteExp
  apply Finset.sum_congr rfl
  intro k _
  calc
    ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
        (↑((Nat.factorial k : ℚ)⁻¹) : ℂ) • bilinearForm n K ^ k := by
          rw [Rat.cast_inv, Rat.cast_natCast]
    _ = _ := grassmann_rat_smul _ _

/-- The Fourier image of the actual insertion, before adjoining either free quadratic factor. -/
noncomputable def torusFirstStepConvolutionInsertion
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y A))

/-- Substitution in the actual Fourier-transformed Berezin integrand sends the insertion and
the quadratic factor through the same field sum. -/
theorem torusFirstStep_singularTwist_substitution
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    let χ := torusFirstStepConvolutionCutoff T C y
    let μ := torusFirstStepConvolutionSymbol T C y
    firstStepConvolutionSubstitution χ
      (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
          bilinearExp _ (rgBerezinTorusKernel C.weights y))) =
      firstStepConvolutionSubstitution χ
        (torusFirstStepConvolutionInsertion D β ξ T hT C y A) *
        IsNilpotent.exp (∑ i, μ i •
          ((∑ j with firstStepConvolutionMode χ j = i, psiB j) *
            (∑ j with firstStepConvolutionMode χ j = i, psiW j))) := by
  dsimp only
  rw [map_mul, map_mul, map_bilinearExp,
    torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal]
  rw [IsNilpotent.map_exp ⟨_, bilinearForm_pow_eq_zero _⟩,
    firstStepConvolutionSubstitution_diagonal]
  rfl

/-- The free normalization left after fast integration. Endpoint modes contribute their
original symbol when the cutoff is zero and the factor one when it is one. -/
noncomputable def firstStepConvolutionNormalization {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) : ℂ :=
  (∏ i with χ i = 0, μ i) * ∏ i with 0 < χ i ∧ χ i < 1, (χ i : ℂ)

/-- The slow quadratic kernel uses only positive-cutoff modes, including the vanishing
symbols. -/
noncomputable def firstStepConvolutionSlowKernel {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix (Fin (Fintype.card (FirstStepConvolutionSlow χ)))
      (Fin (Fintype.card (FirstStepConvolutionSlow χ))) ℂ :=
  Matrix.diagonal fun j =>
    let i := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j
    μ i / (χ i : ℂ)

/-- The normalized fast Gaussian covariance divides by symbols on the fast carrier only. -/
noncomputable def firstStepConvolutionFastCovariance {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix (Fin (Fintype.card (FirstStepConvolutionFast χ)))
      (Fin (Fintype.card (FirstStepConvolutionFast χ))) ℂ :=
  Matrix.diagonal fun j =>
    let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
    ((1 - χ i : ℝ) : ℂ) / μ i

/-- The explicit scalar times the free slow normalization is the original free determinant.
The equality is multiplicative so it includes singular slow quadratic kernels. -/
theorem firstStepConvolutionNormalization_mul_slowDet {n : ℕ} (μ : Fin n → ℂ)
    (χ : Fin n → ℝ) (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1) :
    firstStepConvolutionNormalization μ χ * (firstStepConvolutionSlowKernel μ χ).det =
      (Matrix.diagonal μ).det := by
  have hslow : (firstStepConvolutionSlowKernel μ χ).det =
      ∏ i with 0 < χ i, μ i / (χ i : ℂ) := by
    rw [firstStepConvolutionSlowKernel, Matrix.det_diagonal]
    calc
      _ = ∏ i : FirstStepConvolutionSlow χ, μ i / (χ i : ℂ) :=
        Equiv.prod_comp (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm
          (fun i => μ i / (χ i : ℂ))
      _ = _ := (Finset.prod_subtype (Finset.univ.filter fun i => 0 < χ i)
        (fun i => Finset.mem_filter_univ i) (fun i => μ i / (χ i : ℂ))).symm
  have hmiddle : (∏ i with 0 < χ i ∧ χ i < 1, (χ i : ℂ)) =
      ∏ i with 0 < χ i, (χ i : ℂ) := by
    apply Finset.prod_subset
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
      exact hi.1
    · intro i hi hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hnot
      have he : χ i = 1 := le_antisymm (hχ i).2 (le_of_not_gt fun h => hnot ⟨hi, h⟩)
      simp [he]
  rw [hslow, firstStepConvolutionNormalization, hmiddle, mul_assoc, ← Finset.prod_mul_distrib,
    Matrix.det_diagonal]
  have hprod : (∏ i with 0 < χ i, (χ i : ℂ) * (μ i / (χ i : ℂ))) =
      ∏ i with 0 < χ i, μ i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hpos := (Finset.mem_filter.mp hi).2
    have hn : (χ i : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hpos
    field_simp
  rw [hprod]
  have hzero : (Finset.univ.filter fun i => χ i = 0) =
      Finset.univ.filter fun i => ¬ 0 < χ i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => h.le, fun h => le_antisymm h (hχ i).1⟩
  rw [hzero, mul_comm, Finset.prod_filter_mul_prod_filter_not]

/-- The diagonal joint covariance on the numbered fast and slow blocks. The covariance of a
slow mode in this normalized formula is used only when its original symbol is nonzero. -/
noncomputable def firstStepConvolutionJointCovariance {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix (Fin (Fintype.card (FirstStepConvolutionFast χ) +
      Fintype.card (FirstStepConvolutionSlow χ)))
      (Fin (Fintype.card (FirstStepConvolutionFast χ) +
        Fintype.card (FirstStepConvolutionSlow χ))) ℂ :=
  Matrix.diagonal fun j =>
    Sum.elim (fun a =>
      let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm a
      ((1 - χ i : ℝ) : ℂ) / μ i)
      (fun a =>
        let i := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm a
        (χ i : ℂ) / μ i) (finSumFinEquiv.symm j)

open TiltedIsing.Impl.Dimers in
/-- Gaussian addition on the restricted fast and slow copies for a diagonal mode
covariance. The two endpoint covariances correspond to a missing copy. -/
theorem firstStepConvolution_addition {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (F : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal fun i => (μ i)⁻¹) F =
      gaussianCovarianceFunctional (firstStepConvolutionJointCovariance μ χ)
        (firstStepConvolutionSubstitution χ F) := by
  let B : Fin n → _ → ℂ := fun i j => if firstStepConvolutionMode χ j = i then 1 else 0
  have hnat := LinearMap.congr_fun
    (firstStepGaussianLinearFunctional_naturality
      (firstStepConvolutionJointCovariance μ χ) B B) F
  refine Eq.trans ?_ hnat.symm
  congr 2
  ext i j
  change (Matrix.diagonal fun i => (μ i)⁻¹) i j =
    ∑ a, ∑ b, B i a * firstStepConvolutionJointCovariance μ χ a b * B j b
  have hinner (a : Fin (Fintype.card (FirstStepConvolutionFast χ) +
      Fintype.card (FirstStepConvolutionSlow χ))) :
      (∑ b, B i a * firstStepConvolutionJointCovariance μ χ a b * B j b) =
        B i a * firstStepConvolutionJointCovariance μ χ a a * B j a := by
    apply Finset.sum_eq_single a
    · intro b _ hba
      simp [firstStepConvolutionJointCovariance, Matrix.diagonal_apply_ne _ hba.symm]
    · simp
  simp_rw [hinner]
  by_cases hij : i = j
  · subst j
    let af := Fintype.equivFin (FirstStepConvolutionFast χ)
    let as := Fintype.equivFin (FirstStepConvolutionSlow χ)
    rw [Matrix.diagonal_apply_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [B, firstStepConvolutionMode, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, firstStepConvolutionJointCovariance,
      Matrix.diagonal_apply_eq]
    have hsum (p : Fin n → Prop) [DecidablePred p] (g : Fin n → ℂ) :
        (∑ a : Subtype p, (if a.val = i then 1 else 0 : ℂ) * g a.val *
          (if a.val = i then 1 else 0 : ℂ)) = if p i then g i else 0 := by
      calc
        _ = ∑ a with p a, (if a = i then 1 else 0 : ℂ) * g a *
            (if a = i then 1 else 0 : ℂ) :=
          (Finset.sum_subtype (Finset.univ.filter p)
            (fun a => Finset.mem_filter_univ a)
            (fun a => (if a = i then 1 else 0 : ℂ) * g a *
              (if a = i then 1 else 0 : ℂ))).symm
        _ = ∑ a with p a, if a = i then g a else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          by_cases h : a = i <;> simp [h]
        _ = _ := by simp [Finset.sum_ite_eq']
    rw [← Equiv.sum_comp af, ← Equiv.sum_comp as]
    simp only [af, as, Equiv.symm_apply_apply]
    rw [hsum (fun i => χ i < 1) (fun a => ((1 - χ a : ℝ) : ℂ) / μ a),
      hsum (fun i => 0 < χ i) (fun a => (χ a : ℂ) / μ a)]
    have hf : (if χ i < 1 then ((1 - χ i : ℝ) : ℂ) / μ i else 0) =
        ((1 - χ i : ℝ) : ℂ) / μ i := by
      split_ifs with h
      · rfl
      · have he : χ i = 1 := le_antisymm (hχ i).2 (le_of_not_gt h)
        simp [he]
    have hs : (if 0 < χ i then (χ i : ℂ) / μ i else 0) = (χ i : ℂ) / μ i := by
      split_ifs with h
      · rfl
      · have he : χ i = 0 := le_antisymm (le_of_not_gt h) (hχ i).1
        simp [he]
    rw [hf, hs, ← add_div]
    push_cast
    rw [sub_add_cancel, one_div]
  · rw [Matrix.diagonal_apply_ne _ hij]
    symm
    apply Finset.sum_eq_zero
    intro a _
    by_cases hi : firstStepConvolutionMode χ a = i
    · have hj : ¬firstStepConvolutionMode χ a = j := fun hj => hij (hi.symm.trans hj)
      simp [B, hj]
    · simp [B, hi]

/-- Diagonal fast quadratic kernel on the modes with cutoff less than one. -/
noncomputable def firstStepConvolutionFastKernel {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix (Fin (Fintype.card (FirstStepConvolutionFast χ)))
      (Fin (Fintype.card (FirstStepConvolutionFast χ))) ℂ :=
  Matrix.diagonal fun j =>
    let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
    μ i / ((1 - χ i : ℝ) : ℂ)

/-- The free quadratic kernel on the actual fast and slow copies, with zero
symbols retained in the slow block. -/
noncomputable def firstStepConvolutionJointKernel {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix (Fin (Fintype.card (FirstStepConvolutionFast χ) +
      Fintype.card (FirstStepConvolutionSlow χ)))
      (Fin (Fintype.card (FirstStepConvolutionFast χ) +
        Fintype.card (FirstStepConvolutionSlow χ))) ℂ :=
  Matrix.diagonal fun j =>
    Sum.elim (fun a => firstStepConvolutionFastKernel μ χ a a)
      (fun a => firstStepConvolutionSlowKernel μ χ a a) (finSumFinEquiv.symm j)

private theorem firstStepConvolutionJointKernel_det {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    (firstStepConvolutionJointKernel μ χ).det =
      (firstStepConvolutionFastKernel μ χ).det * (firstStepConvolutionSlowKernel μ χ).det := by
  simp only [firstStepConvolutionJointKernel, Matrix.det_diagonal]
  rw [← Equiv.prod_comp finSumFinEquiv]
  simp [Fintype.prod_sum_type, firstStepConvolutionFastKernel, firstStepConvolutionSlowKernel]

private theorem firstStepDiagonal_inv {n : ℕ} (d : Fin n → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹.transpose = Matrix.diagonal (fun i => (d i)⁻¹) := by
  have h : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hd i)
  rw [h, Matrix.diagonal_transpose]

private theorem firstStepConvolutionJointKernel_inv {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) (hμ : ∀ i, μ i ≠ 0) :
    (firstStepConvolutionJointKernel μ χ)⁻¹.transpose =
      firstStepConvolutionJointCovariance μ χ := by
  rw [firstStepConvolutionJointKernel, firstStepDiagonal_inv]
  · unfold firstStepConvolutionJointCovariance
    congr 1
    funext j
    cases h : finSumFinEquiv.symm j with
    | inl i => simp [h, firstStepConvolutionFastKernel, inv_div]
    | inr i => simp [h, firstStepConvolutionSlowKernel, inv_div]
  · intro j
    cases h : finSumFinEquiv.symm j with
    | inl i =>
      let a := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm i
      simp only [h, Sum.elim_inl, firstStepConvolutionFastKernel, Matrix.diagonal_apply_eq]
      exact div_ne_zero (hμ a) (by exact_mod_cast sub_ne_zero.mpr (ne_of_gt a.prop))
    | inr i =>
      let a := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm i
      simp only [h, Sum.elim_inr, firstStepConvolutionSlowKernel, Matrix.diagonal_apply_eq]
      exact div_ne_zero (hμ a) (by exact_mod_cast ne_of_gt a.prop)

private theorem firstStepDiagonal_det_ne_zero {n : ℕ} (d : Fin n → ℂ)
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

/-- The fast quadratic determinant is nonzero whenever the symbols on its carrier are. -/
theorem firstStepConvolutionFastKernel_det_ne_zero {n : ℕ} (μ : Fin n → ℂ)
    (χ : Fin n → ℝ) (hμ : ∀ i, χ i < 1 → μ i ≠ 0) :
    (firstStepConvolutionFastKernel μ χ).det ≠ 0 := by
  apply firstStepDiagonal_det_ne_zero
  intro j
  let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
  exact div_ne_zero (hμ i i.prop) (by exact_mod_cast sub_ne_zero.mpr (ne_of_gt i.prop))

open scoped FirstSourceGaussianBanach in
set_option backward.isDefEq.respectTransparency false in
private theorem continuous_berezin_mul_bilinearExp {n : ℕ} (F : Algebra n) :
    Continuous (fun K : Matrix (Fin n) (Fin n) ℂ => berezin n (F * bilinearExp n K)) := by
  letI := FirstSourceGaussianBanach.externalRing n
  letI := FirstSourceGaussianBanach.externalAlgebra n
  have hform : Continuous (bilinearForm n) := by
    unfold bilinearForm
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply_apply i j).smul (continuous_const (y := pair i j))
  have hexp : Continuous (fun K : Matrix (Fin n) (Fin n) ℂ =>
      bilinearExp n K) := by
    unfold bilinearExp finiteExp
    exact continuous_finsetSum _ fun i _ => (hform.pow i).const_smul ((i.factorial : ℂ)⁻¹)
  exact (berezin n).continuous_of_finiteDimensional.comp (continuous_const.mul hexp)

open TiltedIsing.Impl.Dimers in
private theorem firstStepConvolution_berezin_of_nonzero {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ i, μ i ≠ 0) (F : Algebra n) :
    (firstStepConvolutionFastKernel μ χ).det *
        berezin n (F * bilinearExp n (Matrix.diagonal μ)) =
      firstStepConvolutionNormalization μ χ *
        berezin _ (firstStepConvolutionSubstitution χ F *
          bilinearExp _ (firstStepConvolutionJointKernel μ χ)) := by
  have hfast := firstStepConvolutionFastKernel_det_ne_zero μ χ (fun i _ => hμ i)
  have hslow : (firstStepConvolutionSlowKernel μ χ).det ≠ 0 := by
    apply firstStepDiagonal_det_ne_zero
    intro j
    let i := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j
    exact div_ne_zero (hμ i) (by exact_mod_cast ne_of_gt i.prop)
  have hjoint : (firstStepConvolutionJointKernel μ χ).det ≠ 0 := by
    rw [firstStepConvolutionJointKernel_det]
    exact mul_ne_zero hfast hslow
  have horig := firstStepDiagonal_det_ne_zero μ hμ
  have ha := firstStepConvolution_addition μ χ hχ F
  rw [← firstStepDiagonal_inv μ hμ, ← firstStepConvolutionJointKernel_inv μ χ hμ,
    gaussianCovarianceFunctional_eq_gaussianExpectation _ horig,
    gaussianCovarianceFunctional_eq_gaussianExpectation _ hjoint] at ha
  simp only [gaussianExpectationLinearMap_apply] at ha
  rw [berezin_rewriting _ horig, berezin_rewriting _ hjoint, ha,
    firstStepConvolutionJointKernel_det, ← firstStepConvolutionNormalization_mul_slowDet μ χ hχ]
  ring

/-- The weighted Berezin addition identity on the true fast and slow carriers, for every
insertion. Both sides are polynomial in the symbols, including when the slow kernel is
singular. No inverse of a zero symbol occurs in the integral. -/
theorem firstStepConvolution_berezin {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (F : Algebra n) :
    (firstStepConvolutionFastKernel μ χ).det *
        berezin n (F * bilinearExp n (Matrix.diagonal μ)) =
      firstStepConvolutionNormalization μ χ *
        berezin _ (firstStepConvolutionSubstitution χ F *
          bilinearExp _ (firstStepConvolutionJointKernel μ χ)) := by
  have hf : Continuous (fun ν : Fin n → ℂ => (firstStepConvolutionFastKernel ν χ).det) := by
    unfold firstStepConvolutionFastKernel
    fun_prop
  have hN : Continuous (fun ν : Fin n → ℂ => firstStepConvolutionNormalization ν χ) := by
    unfold firstStepConvolutionNormalization
    fun_prop
  have hK : Continuous (fun ν : Fin n → ℂ => firstStepConvolutionJointKernel ν χ) := by
    apply continuous_matrix
    intro i j
    rw [show (fun ν : Fin n → ℂ => firstStepConvolutionJointKernel ν χ i j) =
        (if i = j then (fun ν => firstStepConvolutionJointKernel ν χ i i) else 0) by
      split_ifs with h
      · subst j; rfl
      · funext ν; simp [firstStepConvolutionJointKernel, Matrix.diagonal_apply_ne _ h]]
    split_ifs
    · simp only [firstStepConvolutionJointKernel, Matrix.diagonal_apply_eq]
      cases finSumFinEquiv.symm i <;>
        simp only [Sum.elim_inl, Sum.elim_inr, firstStepConvolutionFastKernel,
          firstStepConvolutionSlowKernel, Matrix.diagonal_apply_eq] <;> fun_prop
    · exact continuous_const
  have hl := hf.mul ((continuous_berezin_mul_bilinearExp F).comp
    continuous_id.matrix_diagonal)
  have hr := hN.mul ((continuous_berezin_mul_bilinearExp
    (firstStepConvolutionSubstitution χ F)).comp hK)
  have hd : Dense (Set.pi Set.univ (fun _ : Fin n => ({0}ᶜ : Set ℂ))) :=
    dense_pi Set.univ fun _ _ => dense_compl_singleton 0
  have hs : Set.pi Set.univ (fun _ : Fin n => ({0}ᶜ : Set ℂ)) ⊆
      {ν | (firstStepConvolutionFastKernel ν χ).det *
          berezin n (F * bilinearExp n (Matrix.diagonal ν)) =
        firstStepConvolutionNormalization ν χ *
          berezin _ (firstStepConvolutionSubstitution χ F *
            bilinearExp _ (firstStepConvolutionJointKernel ν χ))} := by
    intro ν hν
    exact firstStepConvolution_berezin_of_nonzero ν χ hχ
      (fun i => by simpa using hν i (Set.mem_univ _)) F
  exact closure_minimal hs (isClosed_eq hl hr) (hd.closure_eq ▸ Set.mem_univ μ)

/-- The fast quadratic kernel realizes exactly the diagonal covariance on the fast carrier. -/
theorem firstStepConvolutionFastKernel_inverse {n : ℕ} (μ : Fin n → ℂ)
    (χ : Fin n → ℝ) (hμ : ∀ i, χ i < 1 → μ i ≠ 0) :
    (firstStepConvolutionFastKernel μ χ)⁻¹.transpose =
      firstStepConvolutionFastCovariance μ χ := by
  unfold firstStepConvolutionFastKernel firstStepConvolutionFastCovariance
  rw [firstStepDiagonal_inv]
  · congr 1
    funext j
    exact inv_div _ _
  · intro j
    let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
    exact div_ne_zero (hμ i i.prop) (by exact_mod_cast sub_ne_zero.mpr (ne_of_gt i.prop))

/-- Gaussian addition on the actual cutoff carriers for an arbitrary mode polynomial, with
Berezin Fubini applied before canceling the fast determinant. The outer slow integral has its
quadratic coefficient `μ/χ` even at a vanishing symbol. -/
theorem firstStepConvolution_iteratedBerezin {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (F : Algebra n) :
    let m := Fintype.card (FirstStepConvolutionFast χ)
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    (firstStepConvolutionFastKernel μ χ).det *
        berezin n (F * bilinearExp n (Matrix.diagonal μ)) =
      firstStepConvolutionNormalization μ χ *
        berezin k (firstStepFastBerezinPartial m k
          (firstStepConvolutionSubstitution χ F *
            bilinearExp (m + k) (firstStepConvolutionJointKernel μ χ))) := by
  dsimp only
  let X := firstStepConvolutionSubstitution χ F *
    bilinearExp _ (firstStepConvolutionJointKernel μ χ)
  have hF := firstStepBerezin_fubini_after_two_equivs rfl
    (LinearEquiv.refl ℂ (GeneratorSpace _)) (LinearEquiv.refl ℂ (GeneratorSpace _)) X
  have hsplit : berezin _ X = berezin _ (firstStepFastBerezinPartial _ _ X) := by
    simpa [LinearMap.toMatrix_id, ExteriorAlgebra.map_id] using hF
  rw [← hsplit]
  exact firstStepConvolution_berezin μ χ hχ F

private noncomputable def firstStepJoinedDiagonal {m k : ℕ}
    (f : Fin m → ℂ) (s : Fin k → ℂ) : Matrix (Fin (m + k)) (Fin (m + k)) ℂ :=
  Matrix.diagonal (Sum.elim f s ∘ finSumFinEquiv.symm)

private theorem firstStepJoinedDiagonal_det {m k : ℕ} (f : Fin m → ℂ) (s : Fin k → ℂ) :
    (firstStepJoinedDiagonal f s).det =
      (Matrix.diagonal f).det * (Matrix.diagonal s).det := by
  simp only [firstStepJoinedDiagonal, Matrix.det_diagonal]
  rw [← Equiv.prod_comp finSumFinEquiv]
  simp [Fintype.prod_sum_type]

private theorem firstStepJoinedDiagonal_eq_blocks {m k : ℕ} (f : Fin m → ℂ) (s : Fin k → ℂ) :
    firstStepJoinedDiagonal f s =
      firstStepSplitCovariance (Matrix.diagonal f) (Matrix.diagonal s) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [firstStepJoinedDiagonal, firstStepSplitCovariance, Matrix.diagonal_apply,
      ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

open Dimers in
private theorem firstStepJoinedDiagonal_berezin_of_slow_ne_zero
    {m k : ℕ} (f : Fin m → ℂ) (s : Fin k → ℂ)
    (hf : ∀ i, f i ≠ 0) (hs : ∀ j, s j ≠ 0) (F : Algebra (m + k)) :
    berezin (m + k) (F * bilinearExp (m + k) (firstStepJoinedDiagonal f s)) =
      (Matrix.diagonal f).det *
        berezin k (firstStepGaussianConvolutionPartial m k
          (Matrix.diagonal fun i => (f i)⁻¹) F * bilinearExp k (Matrix.diagonal s)) := by
  have hd : (firstStepJoinedDiagonal f s).det ≠ 0 := by
    rw [firstStepJoinedDiagonal_det]
    exact mul_ne_zero (firstStepDiagonal_det_ne_zero f hf) (firstStepDiagonal_det_ne_zero s hs)
  have hj : (firstStepJoinedDiagonal f s)⁻¹.transpose =
      firstStepSplitCovariance (Matrix.diagonal fun i => (f i)⁻¹)
        (Matrix.diagonal fun i => (s i)⁻¹) := by
    unfold firstStepJoinedDiagonal
    rw [firstStepDiagonal_inv]
    · rw [← firstStepJoinedDiagonal_eq_blocks]
      congr 1
      funext j
      cases h : finSumFinEquiv.symm j <;> simp [Function.comp_apply, h]
    · intro j
      cases h : finSumFinEquiv.symm j
      · simpa [Function.comp_apply, h] using hf _
      · simpa [Function.comp_apply, h] using hs _
  have h := firstStepGaussianConvolutionPartial_then_gaussian
    (Matrix.diagonal fun i => (f i)⁻¹) (Matrix.diagonal_transpose _)
    (Matrix.diagonal fun i => (s i)⁻¹) F
  rw [← hj, ← firstStepDiagonal_inv s hs,
    gaussianCovarianceFunctional_eq_gaussianExpectation _ hd,
    gaussianCovarianceFunctional_eq_gaussianExpectation _
      (firstStepDiagonal_det_ne_zero s hs)] at h
  simp only [gaussianExpectationLinearMap_apply] at h
  rw [berezin_rewriting _ hd, berezin_rewriting _ (firstStepDiagonal_det_ne_zero s hs),
    ← h, firstStepJoinedDiagonal_det, mul_assoc]

/-- The ordered partial expectation followed by a slow Berezin integral agrees with the
joint weighted Berezin integral. The fast quadratic kernel is nonsingular and the slow
quadratic kernel may be singular. -/
private theorem firstStepGaussianConvolutionPartial_then_berezin
    {m k : ℕ} (f : Fin m → ℂ) (s : Fin k → ℂ) (hf : ∀ i, f i ≠ 0)
    (F : Algebra (m + k)) :
    berezin (m + k) (F * bilinearExp (m + k) (firstStepJoinedDiagonal f s)) =
      (Matrix.diagonal f).det *
        berezin k (firstStepGaussianConvolutionPartial m k
          (Matrix.diagonal fun i => (f i)⁻¹) F * bilinearExp k (Matrix.diagonal s)) := by
  have hj : Continuous (fun v : Fin k → ℂ => firstStepJoinedDiagonal f v) := by
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro j
    cases h : finSumFinEquiv.symm j <;>
      simp only [firstStepJoinedDiagonal, Function.comp_apply, h, Sum.elim_inl, Sum.elim_inr] <;>
      fun_prop
  have hl := (continuous_berezin_mul_bilinearExp F).comp hj
  have hr := ((continuous_berezin_mul_bilinearExp
    (firstStepGaussianConvolutionPartial m k (Matrix.diagonal fun i => (f i)⁻¹) F)).comp
    continuous_id.matrix_diagonal).const_mul (Matrix.diagonal f).det
  have hd : Dense (Set.pi Set.univ (fun _ : Fin k => ({0}ᶜ : Set ℂ))) :=
    dense_pi Set.univ fun _ _ => dense_compl_singleton 0
  have hsub : Set.pi Set.univ (fun _ : Fin k => ({0}ᶜ : Set ℂ)) ⊆
      {v | berezin (m + k) (F * bilinearExp (m + k) (firstStepJoinedDiagonal f v)) =
      (Matrix.diagonal f).det * berezin k (firstStepGaussianConvolutionPartial m k
        (Matrix.diagonal fun i => (f i)⁻¹) F * bilinearExp k (Matrix.diagonal v))} := by
    intro v hv
    exact firstStepJoinedDiagonal_berezin_of_slow_ne_zero f v hf
      (fun i => by simpa using hv i (Set.mem_univ _)) F
  exact closure_minimal hsub (isClosed_eq hl hr) (hd.closure_eq ▸ Set.mem_univ s)

/-- Applying the cutoff substitution to any mode polynomial, the normalized fast
expectation has covariance `(1−χ)/μ` and leaves the slow Berezin polynomial with quadratic
coefficient `μ/χ`. Only the symbols on the fast carrier need to be nonzero. -/
theorem firstStepConvolution_gaussian {n : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ) (hχ : ∀ i, χ i ∈ Set.Icc (0 : ℝ) 1)
    (hμ : ∀ i, χ i < 1 → μ i ≠ 0) (F : Algebra n) :
    let m := Fintype.card (FirstStepConvolutionFast χ)
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    berezin n (F * bilinearExp n (Matrix.diagonal μ)) =
      firstStepConvolutionNormalization μ χ *
        berezin k (firstStepGaussianConvolutionPartial m k
          (firstStepConvolutionFastCovariance μ χ) (firstStepConvolutionSubstitution χ F) *
            bilinearExp k (firstStepConvolutionSlowKernel μ χ)) := by
  dsimp only
  let m := Fintype.card (FirstStepConvolutionFast χ)
  let k := Fintype.card (FirstStepConvolutionSlow χ)
  let f : Fin m → ℂ := fun j =>
    let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
    μ i / ((1 - χ i : ℝ) : ℂ)
  let s : Fin k → ℂ := fun j =>
    let i := (Fintype.equivFin (FirstStepConvolutionSlow χ)).symm j
    μ i / (χ i : ℂ)
  have hf (j : Fin m) : f j ≠ 0 := by
    let i := (Fintype.equivFin (FirstStepConvolutionFast χ)).symm j
    exact div_ne_zero (hμ i i.prop) (by exact_mod_cast sub_ne_zero.mpr (ne_of_gt i.prop))
  have hj : firstStepJoinedDiagonal f s = firstStepConvolutionJointKernel μ χ := by
    unfold firstStepJoinedDiagonal firstStepConvolutionJointKernel
    congr 1
    funext j
    cases h : finSumFinEquiv.symm j <;>
      simp [h, f, s, firstStepConvolutionFastKernel, firstStepConvolutionSlowKernel]
  have hcov : Matrix.diagonal (fun i => (f i)⁻¹) =
      firstStepConvolutionFastCovariance μ χ := by
    unfold firstStepConvolutionFastCovariance
    congr 1
    funext j
    exact inv_div _ _
  have h := firstStepGaussianConvolutionPartial_then_berezin f s hf
    (firstStepConvolutionSubstitution χ F)
  rw [hj, hcov] at h
  change _ = (firstStepConvolutionFastKernel μ χ).det * berezin k
    (firstStepGaussianConvolutionPartial m k (firstStepConvolutionFastCovariance μ χ)
      (firstStepConvolutionSubstitution χ F) *
      bilinearExp k (firstStepConvolutionSlowKernel μ χ)) at h
  rw [firstStepFastBerezin_fubini (F :=
    firstStepConvolutionSubstitution χ F * bilinearExp _ (firstStepConvolutionJointKernel μ χ))] at h
  have hc := firstStepConvolution_iteratedBerezin μ χ hχ F
  dsimp only at hc
  rw [h, mul_left_comm] at hc
  exact mul_left_cancel₀ (firstStepConvolutionFastKernel_det_ne_zero μ χ hμ) hc

/-- The Fourier Jacobian multiplying the site-space Berezin integral to give its value in
mode coordinates. -/
noncomputable def torusFirstStepConvolutionFourierJacobian
    (T : RGTorusShape) (y : Fin 3 → ℂ) : ℂ :=
  LinearMap.det (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap

/-- Each vanishing actual mode is absent from the fast kernel, is present on the slow
carrier, and has zero quadratic coefficient there. -/
theorem torusFirstStep_singularTwist_slowCoefficient_at_zero
    (T : RGTorusShape) (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hi : torusFirstStepConvolutionSymbol T C y i = 0) :
    let χ := torusFirstStepConvolutionCutoff T C y
    let μ := torusFirstStepConvolutionSymbol T C y
    ∃ j : FirstStepConvolutionSlow χ, j.val = i ∧ χ i = 1 ∧
      firstStepConvolutionSlowKernel μ χ
        (Fintype.equivFin (FirstStepConvolutionSlow χ) j)
        (Fintype.equivFin (FirstStepConvolutionSlow χ) j) = 0 := by
  dsimp only
  have h : torusFirstStepConvolutionCutoff T C y i = 1 := by
    contrapose! hi
    let η := (torusFirstStepCharacterModeIndex T).symm i
    rw [torusFirstStepConvolutionSymbol, rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂]
    apply singularTwist_symbol_ne_zero_of_cutoff_lt_one C _ (torusFirstStepActualModeMomentum_mem y η)
    exact lt_of_le_of_ne (C.chi_range (torusFirstStepActualModeMomentum y η)).2 hi
  refine ⟨⟨i, by rw [h]; exact zero_lt_one⟩, rfl, h, ?_⟩
  simp [firstStepConvolutionSlowKernel, hi]

/-- The actual `rgBerezin` polynomial is the partial Gaussian expectation on the fast
carrier followed by the unnormalized slow Berezin readout. Its free scalar consists of
the inverse Fourier Jacobian, the zero-cutoff symbols and the intermediate cutoffs
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_singularTwist_iteratedBerezin
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    let χ := torusFirstStepConvolutionCutoff T C y
    let μ := torusFirstStepConvolutionSymbol T C y
    let m := Fintype.card (FirstStepConvolutionFast χ)
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          firstStepConvolutionNormalization μ χ) *
        berezin k (firstStepGaussianConvolutionPartial m k
          (firstStepConvolutionFastCovariance μ χ)
          (firstStepConvolutionSubstitution χ
            (torusFirstStepConvolutionInsertion D β ξ T hT C y A)) *
          bilinearExp k (firstStepConvolutionSlowKernel μ χ)) := by
  dsimp only
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let χ := torusFirstStepConvolutionCutoff T C y
  let μ := torusFirstStepConvolutionSymbol T C y
  let F := torusFirstStepConvolutionInsertion D β ξ T hT C y A
  have hχ (i : Fin n) : χ i ∈ Set.Icc (0 : ℝ) 1 :=
    C.chi_range _
  have hμ (i : Fin n) (hi : χ i < 1) : μ i ≠ 0 := by
    let η := (torusFirstStepCharacterModeIndex T).symm i
    change rgBerezinModeSymbol C.weights y η ≠ 0
    rw [rgBerezinModeSymbol_eq_kasteleyn C.weights y hy hy₁ hy₂]
    exact singularTwist_symbol_ne_zero_of_cutoff_lt_one C _
      (torusFirstStepActualModeMomentum_mem y η) hi
  have hJ : torusFirstStepConvolutionFourierJacobian T y ≠ 0 := by
    rw [torusFirstStepConvolutionFourierJacobian, ← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hmode : berezin n (F * bilinearExp n (Matrix.diagonal μ)) =
      torusFirstStepConvolutionFourierJacobian T y * rgBerezin D β hβ ξ hξ T hT C.weights y hy A := by
    have h := torusFirstStep_rgBerezin_actualFourierChange D β hβ ξ hξ T hT C.weights y hy A
    have hexp : bilinearExp n (Matrix.diagonal μ) =
        IsNilpotent.exp (bilinearForm n (Matrix.diagonal μ)) := by
      simpa using map_bilinearExp (AlgHom.id ℂ (Algebra n)) (Matrix.diagonal μ)
    rw [map_mul, map_bilinearExp, torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal,
      LinearMap.det_toMatrix] at h
    rw [hexp]
    exact h
  have h := firstStepConvolution_gaussian μ χ hχ hμ F
  dsimp only at h
  rw [hmode] at h
  apply mul_left_cancel₀ hJ
  rw [h]
  simp [μ, χ, F, mul_assoc, hJ]

/-- The singular-twist node retains the six modewise and zero-cutoff clauses and adds the
mixed-mode identity on the original source and interaction insertion (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_singularTwist_node
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    ((∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      TorusFirstStepActualModeLaw C y η) ∧
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      0 < torusFirstStepActualModeCutoff C y η →
      torusFirstStepActualModeCutoff C y η < 1 →
      ∀ {d : ℕ} (F : GaussianExternalAlgebra 1 d),
        externalCovarianceFunctional
            (Matrix.of fun _ _ : Fin 1 => (rgBerezinModeSymbol C.weights y η)⁻¹) F =
          externalCovarianceFunctional
            (firstStepGaussianAdditionDirectSumCovariance
              (Matrix.of fun _ _ : Fin 1 =>
                ((1 - torusFirstStepActualModeCutoff C y η : ℝ) : ℂ) /
                  rgBerezinModeSymbol C.weights y η)
              (Matrix.of fun _ _ : Fin 1 =>
                (torusFirstStepActualModeCutoff C y η : ℂ) /
                  rgBerezinModeSymbol C.weights y η))
            (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap 1 d) F)) ∧
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (rgBerezinTorusKernel C.weights y)) =
      bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (Matrix.diagonal fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))) ∧
    (∀ η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
      rgBerezinModeSymbol C.weights y η = 0 →
        torusFirstStepActualModeCutoff C y η = 1 ∧
        (torusFirstStepCharacterModeIndex T) η ∉
          torusFirstStepActualFastModeFinset C y ∧
        Matrix.diagonal (fun i => rgBerezinModeSymbol C.weights y
          ((torusFirstStepCharacterModeIndex T).symm i))
            ((torusFirstStepCharacterModeIndex T) η)
            ((torusFirstStepCharacterModeIndex T) η) = 0) ∧
    (∀ i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)),
      i ∉ torusFirstStepActualFastModeFinset C y →
        0 < torusFirstStepActualModeCutoff C y
          ((torusFirstStepCharacterModeIndex T).symm i)) ∧
    ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y)))))))) ∧
    (let χ := torusFirstStepConvolutionCutoff T C y
    let μ := torusFirstStepConvolutionSymbol T C y
    let m := Fintype.card (FirstStepConvolutionFast χ)
    let k := Fintype.card (FirstStepConvolutionSlow χ)
    rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ *
          firstStepConvolutionNormalization μ χ) *
        berezin k (firstStepGaussianConvolutionPartial m k
          (firstStepConvolutionFastCovariance μ χ)
          (firstStepConvolutionSubstitution χ
            (torusFirstStepConvolutionInsertion D β ξ T hT C y A)) *
          bilinearExp k (firstStepConvolutionSlowKernel μ χ))) := by
  exact ⟨torusFirstStep_singularTwist_actual_rgBerezin D β hβ ξ hξ T hT C y hy hy₁ hy₂ A,
    torusFirstStep_singularTwist_iteratedBerezin D β hβ ξ hξ T hT C y hy hy₁ hy₂ A⟩

/-! ## `thm:torus-first-step#singular-twist`

The verbatim statement is the signature of `torusFirstStep_singularTwist_node` immediately
above.

- Ambient data: `D`, `β`, `ξ`, `T` and their membership witnesses select the actual
  `RGAdmissible` finite-torus integral. `C` selects the source cutoff and liquid weights.
- Twist quantifiers: `hy` is source orientation-one normalization `y₁ = 1` in zero-based
  Lean indexing. `hy₁` and `hy₂` impose the two remaining unit moduli.
- Modes: the first two clauses give the three cutoff cases and the intermediate Gaussian
  addition for arbitrary external coefficients. The third identifies the quadratic
  matrix on actual Fourier coordinates.
- Zero symbols: the fourth clause gives cutoff one, exclusion from the zero-cutoff block,
  and coefficient zero. In the last clause, such modes lie in the positive-cutoff carrier
  and `firstStepConvolutionSlowKernel` uses coefficient zero there.
- Positive cutoff: the fifth clause identifies the strictly positive cutoff among modes
  retained by zero-cutoff Fubini, whose exact integral is stated in the sixth clause.
- Mixed-mode readout: the last clause replaces the full Fourier insertion by the field
  substitution on the cutoff carriers and integrates the fast variables before the
  unnormalized slow Berezin readout.
- Scalar: the inverse Fourier Jacobian returns to the site-space measure.
  `firstStepConvolutionNormalization` is the product of symbols for cutoff zero and cutoffs
  for the intermediate modes. The fast expectation uses precisely the covariance on the
  `χ < 1` carrier. The slow integral has no Gaussian normalization.
-/

end TiltedIsing.Impl.RG

end
