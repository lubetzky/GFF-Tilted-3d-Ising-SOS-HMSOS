-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
public import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Actual finite Gaussian coefficients of selected quotient data

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. A complete quotient datum can be
integrated with a single finite covariance matrix. The repeated
position and jet labels are pulled back to the distinct occurrences
of the selected words. The equality holds before extracting exterior
coefficients of the retained fields.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The actual gauged quotient shell is the two-sided Fourier pullback
of its multiplier on the shifted finite grid. One inverse volume is
included in the black field map, and each field carries its own jet. -/
theorem finiteVolumeJetGaugeShell_eq_fourier_pullback
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (g : (ℝ × ℝ) → ℂ) (w : Fin 2) (m m' : JetMultiIndex)
    (x y : (ℤ × ℤ) ⧸ Γ) :
    let Q := (ℤ × ℤ) ⧸ Γ
    let q := fun χ : AddChar Q ℂ => infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
    finiteVolumeJetGaugeShell Γ τ g w m m' (x - y) =
      ∑ χ : AddChar Q ℂ,
        (((Fintype.card Q : ℂ)⁻¹ * jetLegMultiplier (jetBlackLabel w) m (q χ)) * χ x) *
          g (q χ) * (jetLegMultiplier (jetWhiteLabel w) m' (q χ) * (χ y)⁻¹) := by
  intro Q q
  unfold finiteVolumeJetGaugeShell jetFiniteVolumeShellJet
  rw [mul_comm (τ _), mul_assoc, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  have hχ : χ (x - y) = χ x * (χ y)⁻¹ := by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  rw [infraredShiftedCharacter_planeWave Γ τ hτ, infraredTorusImageEquiv_quotient, hχ]
  dsimp only [Q, q, jetShellJetSymbol]
  have ht := (τ.val_isUnit (infraredTorusImageEquiv Γ (x - y, 0))).ne_zero
  field_simp [ht]
  <;> ring

/-- The actual finite Gaussian functional on both field spaces pulls
back the integrated covariance along a colour-linear substitution and
transports the retained fields by their specified map. -/
theorem externalCovarianceFunctional_colourLinear_naturality
    {n m d e : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (B W : Fin n → Fin m → ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C
      (ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap t) F) =
      ExteriorAlgebra.map t
        (externalCovarianceFunctional
          (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) F) := by
  let f := firstStepGaussianLinearGeneratorMap B W
  let C' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
  have hinl : (f.prodMap t).comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace e)).comp f := by
    ext x <;> simp
  have hinr : (f.prodMap t).comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace e)).comp t := by
    ext x <;> simp
  have hinl_apply (X : Algebra n) :
      ExteriorAlgebra.map (f.prodMap t)
        (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace e))
        (ExteriorAlgebra.map f X) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinl,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have hinr_apply (X : Algebra d) :
      ExteriorAlgebra.map (f.prodMap t)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) X) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace e))
        (ExteriorAlgebra.map t X) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinr,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have he : (externalCovarianceFunctional (d := e) C).comp
      (ExteriorAlgebra.map (f.prodMap t)).toLinearMap =
      (ExteriorAlgebra.map t).toLinearMap.comp (externalCovarianceFunctional (d := d) C') := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, v, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord,
      map_mul, hinl_apply, hinr_apply, externalCovarianceFunctional_separated, map_smul]
    rw [show gaussianCovarianceFunctional C
          (ExteriorAlgebra.map f (gaussianColourWord b w)) =
        gaussianCovarianceFunctional C' (gaussianColourWord b w) from
      LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality C B W) _]
  exact LinearMap.congr_fun he F

/-- The same pullback respects every coefficient of the connected
expansion, before any spatial summation or forest identity. -/
theorem gaussianCovarianceJointCumulant_colourLinear_naturality
    {n m d e : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (X : I → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap t) (X i)) =
      ExteriorAlgebra.map t (gaussianCovarianceJointCumulant
        (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) X) := by
  let f := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap t)
  let C' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
  have h (I' : Finset I) :
      externalCovarianceFunctional C ((I'.sort (· ≤ ·)).map (fun i => f (X i))).prod =
        ExteriorAlgebra.map t (externalCovarianceFunctional C' ((I'.sort (· ≤ ·)).map X).prod) := by
    change externalCovarianceFunctional C ((I'.sort (· ≤ ·)).map (f ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact externalCovarianceFunctional_colourLinear_naturality C B W t _
  change gaussianCovarianceJointCumulant C (fun i => f (X i)) =
    ExteriorAlgebra.map t (gaussianCovarianceJointCumulant C' X)
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant,
    gaussianOccurrenceLift_jointMoment, h, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def]
  · simp

/-- A selected actual cumulant gives the signed scalar BBF datum
times the ordered wedge of its retained fields. -/
theorem gaussianCovarianceJointCumulant_selected_eq
    {s q n m d : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : Fin q → Fin m)
    (ψ : Fin n → GeneratorSpace d) (c : Fin s → ℂ) :
    gaussianCovarianceJointCumulant C
      (fun i => c i • a.insertion (gaussianPhysicalSourceVectors b w ψ) i) =
      ((∏ i, c i) * renormalizedVertexCumulant a (C.submatrix b w)) •
        ExteriorAlgebra.ιMulti ℂ n ψ := by
  simp only [← firstSourceCumulantMultilinear_gaussian]
  rw [(firstSourceCumulantMultilinear (externalCovarianceFunctional C)).map_smul_univ]
  simp only [firstSourceCumulantMultilinear_gaussian]
  have hr : renormalizedVertexCumulant a (C.submatrix b w) =
      a.wickSign * gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex
        (C.submatrix b w) := by
    unfold renormalizedVertexCumulant
    rw [a.physical_cumulant id id (renormalizedExternalVectors n) (C.submatrix b w) heven,
      Matrix.submatrix_id_id, renormalizedExternalVectors_monomial, map_smul]
    simp only [smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, mul_one]
    rfl
  rw [a.physical_cumulant b w ψ C heven, hr]
  simp only [smul_smul]
  rfl

/-- Sum all internal labels of the actual finite Gaussian cumulant
on the common quotient covariance matrix. The external fields may be
arbitrary linear combinations of the remaining finite generators. -/
theorem finiteVolumeJet_selectedCumulant_eq_contraction
    {L X : Type*} [Fintype L] [Fintype X] {s q n m d : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : L × X → Fin m)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) (ψ : Fin n → GeneratorSpace d) :
    let g := fun l r => C (b l) (w r)
    let coeff := fun (z : Fin (q + q) → L × X) (i : Fin s) =>
      K i (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2)
    (∑ z : Fin (q + q) → L × X, gaussianCovarianceJointCumulant C
      (fun i => coeff z i • a.insertion (gaussianPhysicalSourceVectors
        (fun j => b (z (Fin.castAdd q j))) (fun j => w (z (Fin.natAdd q j))) ψ) i)) =
      jetKernelOneStepContraction a g K α x • ExteriorAlgebra.ιMulti ℂ n ψ := by
  intro g coeff
  rw [jetKernelOneStepContraction, tsum_fintype, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro z _
  exact gaussianCovarianceJointCumulant_selected_eq a heven C _ _ ψ (coeff z)

end TiltedIsing.Impl.RG
