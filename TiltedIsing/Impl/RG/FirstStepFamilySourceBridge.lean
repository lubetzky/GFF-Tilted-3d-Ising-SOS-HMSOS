-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySummation
public import TiltedIsing.Impl.RG.FirstTreesSourceCumulants
import Mathlib.Tactic

/-! # Original paired-source linkage for family cumulants

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The original covariance
and the original untransformed slow convolutions are linked to the
actual family patch cumulants by the exact column determinant identity.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Entries of the actual transformed cross-input covariance. -/
theorem firstStepFamilyPatchCovariance_apply {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (i j : Fin (Fintype.card (Σ i : V, Fin (n i)))) :
    firstStepFamilyPatchCovariance S D member i j =
      ∑ k, selectedPatchMatrix (S (firstTreePatchEnum n j).1) D.weights k
        (firstTreePatchEnum n j).2 * D.covariance.kernel member
          (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black k) -
            firstTreePatchRows S i) :=
  firstStepFamilyPatchForm_covariance _ _ _ _ _

/-- Ordinary fast covariance on all original input/dimer occurrence labels. -/
noncomputable def firstStepFamilyPatchOriginalCovariance {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι) :
    Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ :=
  fun i j => D.covariance.kernel member
    (selectedPatchFourierCoord (-(S (firstTreePatchEnum n j).1).black
      (firstTreePatchEnum n j).2)-firstTreePatchRows S i)

/-- The actual selected matrix acts separately on each input's columns.
An equality of input labels transports only the finite index type. -/
noncomputable def firstStepFamilyPatchColumnMatrix {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι) :
    Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ :=
  fun j k => if h : (firstTreePatchEnum n k).1 = (firstTreePatchEnum n j).1 then
    selectedPatchMatrix (S (firstTreePatchEnum n j).1) D.weights
      (h ▸ (firstTreePatchEnum n k).2) (firstTreePatchEnum n j).2 else 0

/-- The full block column map gives exactly the selected-matrix
cross-input covariance. All physical coincidences are retained. -/
theorem firstStepFamilyPatchCovariance_pullback {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι) :
    firstStepFamilyPatchCovariance S D member = fun i j =>
      ∑ k, firstStepFamilyPatchColumnMatrix S D member j k * firstStepFamilyPatchOriginalCovariance S D member i k := by
  ext i j
  rw [firstStepFamilyPatchCovariance_apply]
  symm
  calc
    _ = ∑ z : Σ v : V, Fin (n v),
        (if h : z.1 = (firstTreePatchEnum n j).1 then
          selectedPatchMatrix (S (firstTreePatchEnum n j).1) D.weights
            (h ▸ z.2) (firstTreePatchEnum n j).2 else 0) *
        D.covariance.kernel member
          (selectedPatchFourierCoord (-(S z.1).black z.2)-firstTreePatchRows S i) := by
      apply Fintype.sum_equiv (firstTreePatchEnum n)
      intro k
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single (firstTreePatchEnum n j).1]
      · simp
      · intro v hv hne
        simp [hne]
      · simp

/-- The actual coefficient-valued Gaussian cumulant before and after
all per-input fat transformations is the same after covariance pullback.
No positivity or determinant bound is assumed for this algebraic identity. -/
theorem firstStepFamilyPatchGaussianBridge {n t : V → ℕ} {d : ℕ} {I : Type*}
    [Fintype I] [LinearOrder I]
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (X : I → GaussianExternalAlgebra (Fintype.card (Σ i : V, Fin (n i))) d) :
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D member)
      (fun i => ExteriorAlgebra.map
        (firstTreeColumnExternalMap id (firstStepFamilyPatchColumnMatrix S D member)) (X i)) =
      gaussianCovarianceJointCumulant (firstStepFamilyPatchCovariance S D member) X := by
  have h := firstTreeColumnCumulant_naturality
    (firstStepFamilyPatchOriginalCovariance S D member) id (firstStepFamilyPatchColumnMatrix S D member) X
  exact h.trans (congrArg (fun C => gaussianCovarianceJointCumulant C X)
    (firstStepFamilyPatchCovariance_pullback S D member).symm)

/-- Local form of the global occurrence column matrix acting on an
arbitrary vector family. Entries outside the original input block vanish.
-/
theorem firstStepFamilyPatchColumnMatrix_sum {n t : V → ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (f : Fin (Fintype.card (Σ i : V, Fin (n i))) → M)
    (v : V) (i : Fin (n v)) :
    (∑ k, firstStepFamilyPatchColumnMatrix S D member ((firstTreePatchEnum n).symm ⟨v,i⟩) k • f k) =
      ∑ j, selectedPatchMatrix (S v) D.weights j i • f ((firstTreePatchEnum n).symm ⟨v,j⟩) := by
  calc
    _ = ∑ z : Σ v : V, Fin (n v),
        (if h : z.1 = v then selectedPatchMatrix (S v) D.weights (h ▸ z.2) i else 0) •
          f ((firstTreePatchEnum n).symm z) := by
      apply Fintype.sum_equiv (firstTreePatchEnum n)
      intro k
      dsimp only [firstStepFamilyPatchColumnMatrix]
      rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single v]
      · simp
      · intro w hw hne
        simp [hne]
      · simp

/-- The same column matrix must act on the external part of each black
field. The white row external fields are unchanged. -/
noncomputable def firstStepFamilyPatchTransformExternal {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (x : FirstTreePatchLabel n) :
    GeneratorSpace d :=
  if x.2 then e x else
    ∑ j, selectedPatchMatrix (S x.1.1) D.weights j x.1.2 • e (⟨x.1.1,j⟩,false)

/-- The pulled-back complete vector is the actual column combination
of fast-plus-external fields. This precedes exterior multiplication. -/
theorem firstStepFamilyPatchFullVector_column {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) (i : Fin (n v)) :
    firstTreeColumnExternalMap id (firstStepFamilyPatchColumnMatrix S D member)
      (firstTreePatchFullVector (firstStepFamilyPatchTransformExternal S D member e) (⟨v,i⟩,false)) =
      ∑ j, selectedPatchMatrix (S v) D.weights j i •
        firstTreePatchFullVector e (⟨v,j⟩,false) := by
  apply Prod.ext
  · change firstTreeColumnGeneratorMap id (firstStepFamilyPatchColumnMatrix S D member)
      (whiteVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = _
    simp only [Prod.fst_sum,Prod.smul_fst,firstTreePatchFullVector,
      Bool.false_eq_true,ite_false]
    change firstTreeColumnGeneratorMap id (fun j k => firstStepFamilyPatchColumnMatrix S D member j k)
      (whiteVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) =
        ∑ j, selectedPatchMatrix (S v) D.weights j i • whiteVector ((firstTreePatchEnum n).symm ⟨v,j⟩)
    exact (firstTreeColumnGeneratorMap_white id (fun j k => firstStepFamilyPatchColumnMatrix S D member j k)
      ((firstTreePatchEnum n).symm ⟨v,i⟩)).trans
        (firstStepFamilyPatchColumnMatrix_sum S D member (fun k => whiteVector k) v i)
  · simp [firstTreeColumnExternalMap,firstTreePatchFullVector,firstStepFamilyPatchTransformExternal,
      Prod.snd_sum]

/-- The white full vector is unchanged by the block column map. -/
theorem firstStepFamilyPatchFullVector_row {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) (i : Fin (n v)) :
    firstTreeColumnExternalMap id (firstStepFamilyPatchColumnMatrix S D member)
      (firstTreePatchFullVector (firstStepFamilyPatchTransformExternal S D member e) (⟨v,i⟩,true)) =
      firstTreePatchFullVector e (⟨v,i⟩,true) := by
  apply Prod.ext
  · change firstTreeColumnGeneratorMap id (firstStepFamilyPatchColumnMatrix S D member)
      (blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = _
    change firstTreeColumnGeneratorMap id (fun j k => firstStepFamilyPatchColumnMatrix S D member j k)
      (blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)
    exact firstTreeColumnGeneratorMap_black id (fun j k => firstStepFamilyPatchColumnMatrix S D member j k)
      ((firstTreePatchEnum n).symm ⟨v,i⟩)
  · rfl

/-- Each complete transformed input is the original complete input
times its actual selected determinant, including external coordinates. -/
theorem firstStepFamilyPatchFullInput_column {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) :
    ExteriorAlgebra.map (firstTreeColumnExternalMap id (firstStepFamilyPatchColumnMatrix S D member))
      (firstTreePatchFullInput (firstStepFamilyPatchTransformExternal S D member e) v) =
      (selectedPatchMatrix (S v) D.weights).det • firstTreePatchFullInput e v := by
  simp only [firstTreePatchFullInput,map_mul,ExteriorAlgebra.map_apply_ιMulti,
    Function.comp_def]
  simp_rw [firstStepFamilyPatchFullVector_row,firstStepFamilyPatchFullVector_column]
  rw [firstTreeExterior_matrix_identity,mul_smul_comm]

/-- Exact equality of actual Gaussian connected coefficients before and
after the per-input column transformation. Nonsingularity is needed only
for division by the determinant. -/
theorem firstStepFamilyPatchSourceCumulant_eq {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (coefficient : V → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coefficient v ≠ 0 → (selectedPatchMatrix (S v) D.weights).det ≠ 0) :
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D member)
      (fun v => coefficient v • firstTreePatchFullInput e v) =
      firstStepFamilyPatchCumulant S D member coefficient (firstStepFamilyPatchTransformExternal S D member e) := by
  rw [firstStepFamilyPatchCumulant,← firstStepFamilyPatchGaussianBridge]
  congr 1
  funext v
  rw [map_smul,firstStepFamilyPatchFullInput_column,smul_smul]
  by_cases hv : coefficient v = 0
  · simp [hv]
  · rw [div_mul_cancel₀ _ (hdet v hv)]

/-- The literal slow convolution of the original, untransformed physical
fields, on the complete occurrence carrier of the input tuple. -/
noncomputable def firstStepFamilyPatchOriginalExternal {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) : GeneratorSpace d :=
  if x.2 then firstTreeTwoColourVector
    (fun j => ((c*Real.sqrt C.scale : ℝ) : ℂ) *
      D.externalKernel member
        (selectedPatchFourierCoord (-(S x.1.1).white x.1.2)-site j))
    (fun _ : Fin d => 0)
  else firstTreeTwoColourVector (fun _ : Fin d => 0)
    (fun j => ((c/Real.sqrt C.scale : ℝ) : ℂ) *
      D.externalKernel member
        (selectedPatchFourierCoord (-(S x.1.1).black x.1.2)-site j))

/-- The transformed slow convolutions in the majorized actual cumulant
are exactly the column transform of the source slow fields. -/
theorem firstStepFamilyPatchTransformExternal_original {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (site : Fin d → ℤ × ℤ) :
    firstStepFamilyPatchTransformExternal S D member
      (firstStepFamilyPatchOriginalExternal S D member c site) =
      firstStepFamilyPatchConvolutionVector S D member c site := by
  funext x
  obtain ⟨⟨v,i⟩,b⟩ := x
  cases b
  · simp only [firstStepFamilyPatchTransformExternal,firstStepFamilyPatchOriginalExternal,
      firstStepFamilyPatchConvolutionVector,Bool.false_eq_true,ite_false]
    rw [firstTreeTwoColourVector_sum_smul]
    congr 1
    · funext j
      simp
    · funext j
      have hcentre : (firstTreePatchBlackPosition (S v) i).1 = firstBalanceBlackCentre (S v) i := by
        unfold firstTreePatchBlackPosition firstBalanceBlackCentre
        split_ifs <;> rfl
      rw [hcentre,firstStepFamilyBlackKernel,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hsub : firstBalanceBlackCentre (S v) i - (firstBalanceBlackCentre (S v) i-site j) =
          site j := by abel
      rw [hsub]
      ring
  · rfl

/-- Source-connected coefficients are equal to the actual transformed
coefficients already estimated by the tree bounds. This statement is
about the original fast covariance and original slow fields. -/
theorem firstStepFamilyPatchOriginalCumulant_eq {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (site : Fin d → ℤ × ℤ)
    (coefficient : V → ℂ)
    (hdet : ∀ v, coefficient v ≠ 0 → (selectedPatchMatrix (S v) D.weights).det ≠ 0) :
    gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D member)
      (fun v => coefficient v • firstTreePatchFullInput
        (firstStepFamilyPatchOriginalExternal S D member c site) v) =
      firstStepFamilyPatchCumulant S D member coefficient (firstStepFamilyPatchConvolutionVector S D member c site) := by
  rw [← firstStepFamilyPatchTransformExternal_original S D member c site]
  exact firstStepFamilyPatchSourceCumulant_eq S D member coefficient _ hdet

/-- Actual connected coefficient with the source's paired-edge words.
The coefficient already includes all original dimer edge weights.
-/
noncomputable def firstStepFamilyCanonicalSourceCumulant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstTreeCanonicalInput) : Algebra d :=
  let S := fun v => (firstTreeCanonicalInputData L T (p v)).2.2
  let e := firstStepFamilyPatchOriginalExternal S D member c site
  gaussianCovarianceJointCumulant (firstStepFamilyPatchOriginalCovariance S D member)
    (fun v => firstTreeCanonicalInputCoefficient Q D.weights twist (p v) •
      ((firstTreeCanonicalSourceWord L T (p v)).map
        (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod)

/-- Paired ordering changes the complex cumulant by the product of its
vertex phases; it preserves every coefficient norm. The selected-matrix
transformation, including slow convolutions, is justified by the proved
source equality, rather than by defining the source to be transformed.
-/
theorem firstStepFamilyCanonicalSourceCumulant_coordinate_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (c : ℝ)
    {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstTreeCanonicalInput)
    (hdet : ∀ v, firstTreeCanonicalInputCoefficient Q D.weights twist (p v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T (p v)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (firstStepFamilyCanonicalSourceCumulant Q L T D member twist c site p)‖ =
      ‖(monomialBasis d).coord U (firstStepFamilyCanonicalCumulant Q L T D member twist c site p)‖ := by
  let S := fun v => (firstTreeCanonicalInputData L T (p v)).2.2
  let e := firstStepFamilyPatchOriginalExternal S D member c site
  have hphase (v : Fin (r+1)) :
      ∃ z : ℂ, ‖z‖ = 1 ∧
        firstTreeCanonicalInputCoefficient Q D.weights twist (p v) •
          ((firstTreeCanonicalSourceWord L T (p v)).map
            (fun x => ExteriorAlgebra.ι ℂ (firstTreePatchFullVector e (⟨v,x.1⟩,x.2)))).prod =
        z • (firstTreeCanonicalInputCoefficient Q D.weights twist (p v) •
          firstTreePatchFullInput e v) := by
    obtain ⟨z,hz,he⟩ := firstTreeExteriorWord_perm_phase
      (firstTreeCanonicalSourceWord_perm L T (p v))
      (fun x => firstTreePatchFullVector e (⟨v,x.1⟩,x.2))
    refine ⟨z,hz,?_⟩
    simp only [List.map_append,List.prod_append,List.map_ofFn,Function.comp_def,
      List.prod_ofFn,← ExteriorAlgebra.ιMulti_apply] at he
    rw [he,smul_comm]
    rfl
  have hn := firstTreeCumulant_coordinate_norm_of_phases
    (firstStepFamilyPatchOriginalCovariance S D member) _ _ hphase U
  change ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (firstStepFamilyPatchOriginalCovariance S D member) _)‖ = _
  apply hn.trans
  rw [firstStepFamilyPatchOriginalCumulant_eq S D member c site _ hdet]
  rfl

/-- Actual paired-source logarithmic summand, with its exact (r+1)!
symmetry factor. Both labels are parts of the same source coefficient.
-/
noncomputable def firstStepFamilyCanonicalSourceSeriesTerm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : Algebra d :=
  (((i.1+1).factorial : ℂ))⁻¹ •
    firstStepFamilyCanonicalSourceCumulant Q L T D member twist c site i.2

theorem firstStepFamilyCanonicalSourceSeriesTerm_coordinate_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C) (member : ι)
    (twist : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (hdet : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (firstStepFamilyCanonicalSourceSeriesTerm Q L T D member twist c site i)‖ =
      ‖(monomialBasis d).coord U (firstStepFamilyCanonicalSeriesTerm Q L T D member twist c site i)‖ := by
  simp only [firstStepFamilyCanonicalSourceSeriesTerm,firstStepFamilyCanonicalSeriesTerm,map_smul,norm_smul]
  rw [firstStepFamilyCanonicalSourceCumulant_coordinate_norm Q L T D member twist c site i.2
    (fun v => hdet (i.2 v)) U]

end TiltedIsing.Impl.RG
