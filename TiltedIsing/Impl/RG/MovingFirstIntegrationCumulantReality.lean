-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationExteriorReality
public import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedKernel
import TiltedIsing.Impl.RG.SelfEnergyRegularity
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Reality of the moving signed Berezin series

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. Use real linear combinations of separated Gaussian
words and retain the actual signs in the determinant and cumulant.
-/

public section
open Classical
open scoped ComplexConjugate
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge

private def realGaussianWords (n d : ℕ) : Set (GaussianExternalAlgebra n d) :=
  {z | ∃ (r s t : ℕ) (b : Fin r → Fin n) (w : Fin s → Fin n)
    (e : Fin t → GeneratorSpace d),
    (∀ i j, conj (e i j) = e i j) ∧ z = gaussianExternalWord b w e}

private abbrev realGaussianSpan (n d : ℕ) : Submodule ℝ (GaussianExternalAlgebra n d) :=
  Submodule.span ℝ (realGaussianWords n d)

private theorem realGaussianOne (n d : ℕ) : (1 : GaussianExternalAlgebra n d) ∈ realGaussianSpan n d := by
  have h : gaussianExternalWord (Fin.elim0 : Fin 0 → Fin n) (Fin.elim0 : Fin 0 → Fin n)
      (Fin.elim0 : Fin 0 → GeneratorSpace d) ∈ realGaussianSpan n d :=
    Submodule.subset_span ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, rfl⟩
  simpa [gaussianExternalWord, gaussianColourWord] using h

private theorem realGaussianMul {n d : ℕ} {F G : GaussianExternalAlgebra n d}
    (hF : F ∈ realGaussianSpan n d) (hG : G ∈ realGaussianSpan n d) :
    F * G ∈ realGaussianSpan n d := by
  induction hF, hG using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨r, s, t, b, w, e, he, rfl⟩ := hx
    obtain ⟨u, v, a, b', w', e', he', rfl⟩ := hy
    rw [gaussianExternalWord_mul, gaussianColourWord_mul]
    simp only [Units.smul_def, map_zsmul, smul_mul_assoc]
    simp only [← Int.cast_smul_eq_zsmul ℝ]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    apply Submodule.subset_span
    refine ⟨r+u, s+v, t+a, Fin.append b b', Fin.append w w', Fin.append e e', ?_, rfl⟩
    intro i j
    exact Fin.addCases (fun k => by simpa using he k j) (fun k => by simpa using he' k j) i
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simpa only [add_mul] using Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => simpa only [mul_add] using Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => simpa only [mul_smul_comm] using Submodule.smul_mem _ c h

private theorem realGaussianGenerator {n d : ℕ} (i : Fin n) (colour : Bool)
    (e : GeneratorSpace d) (he : ∀ j, conj (e j) = e j) :
    ExteriorAlgebra.ι ℂ ((if colour then blackVector i else whiteVector i), e) ∈ realGaussianSpan n d := by
  have he' : gaussianExternalWord (Fin.elim0 : Fin 0 → Fin n) (Fin.elim0 : Fin 0 → Fin n)
      (fun _ : Fin 1 => e) ∈ realGaussianSpan n d :=
    Submodule.subset_span ⟨0, 0, 1, Fin.elim0, Fin.elim0, fun _ => e, fun _ => he, rfl⟩
  have hslow : ExteriorAlgebra.ι ℂ ((0 : GeneratorSpace n), e) ∈ realGaussianSpan n d := by
    simpa [gaussianExternalWord, gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.map_apply_ι] using he'
  have hfast : ExteriorAlgebra.ι ℂ ((if colour then blackVector i else whiteVector i),
      (0 : GeneratorSpace d)) ∈ realGaussianSpan n d := by
    cases colour
    · have h : gaussianExternalWord (Fin.elim0 : Fin 0 → Fin n) (fun _ : Fin 1 => i)
          (Fin.elim0 : Fin 0 → GeneratorSpace d) ∈ realGaussianSpan n d :=
        Submodule.subset_span ⟨0, 1, 0, Fin.elim0, fun _ => i, Fin.elim0, fun j => j.elim0, rfl⟩
      simpa [gaussianExternalWord, gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.map_apply_ι] using h
    · have h : gaussianExternalWord (fun _ : Fin 1 => i) (Fin.elim0 : Fin 0 → Fin n)
          (Fin.elim0 : Fin 0 → GeneratorSpace d) ∈ realGaussianSpan n d :=
        Submodule.subset_span ⟨1, 0, 0, fun _ => i, Fin.elim0, Fin.elim0, fun j => j.elim0, rfl⟩
      simpa [gaussianExternalWord, gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.map_apply_ι] using h
  have h := Submodule.add_mem _ hfast hslow
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h

private theorem realGaussianListProd {n d : ℕ} {I : Type*} (L : List I)
    (f : I → GaussianExternalAlgebra n d) (h : ∀ i, f i ∈ realGaussianSpan n d) :
    (L.map f).prod ∈ realGaussianSpan n d := by
  induction L with
  | nil => exact realGaussianOne n d
  | cons i L ih => exact realGaussianMul (h i) ih

private theorem realGaussianFunctional {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (hC : ∀ i j, conj (C i j) = C i j)
    {F : GaussianExternalAlgebra n d} (hF : F ∈ realGaussianSpan n d) :
    ExteriorCoordinatesReal (Pi.basisFun ℂ (Fin (2*d))) (externalCovarianceFunctional C F) := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨r, s, t, b, w, e, he, rfl⟩ := hF
    rw [externalCovarianceFunctional_word]
    apply (ExteriorCoordinatesReal.word _ e (by simpa using he)).smul
    by_cases hrs : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord, map_mul]
      congr 1
      · simp [pairNormalization]
      · simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, map_prod,
          Matrix.submatrix_apply, hC]
    · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs, map_zero]
  | zero => simp only [map_zero]; apply ExteriorCoordinatesReal.zero
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul c x _ hx =>
    change ExteriorCoordinatesReal _ (externalCovarianceFunctional C ((c : ℂ) • x))
    rw [map_smul]
    exact hx.smul (Complex.conj_ofReal c)

private theorem exteriorRealListProd {d : ℕ} {I : Type*} (L : List I)
    (f : I → Algebra d) (h : ∀ i, ExteriorCoordinatesReal (Pi.basisFun ℂ (Fin (2*d))) (f i)) :
    ExteriorCoordinatesReal (Pi.basisFun ℂ (Fin (2*d))) (L.map f).prod := by
  induction L with
  | nil =>
    have h := ExteriorCoordinatesReal.basis_word (Pi.basisFun ℂ (Fin (2*d))) (Fin.elim0 : Fin 0 → Fin (2*d))
    simpa using h
  | cons i L ih => exact (h i).mul ih

private theorem realGaussianCumulant {V : Type*} [Fintype V] [LinearOrder V] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j, conj (C i j) = C i j)
    (X : V → GaussianExternalAlgebra n d) (hX : ∀ i, X i ∈ realGaussianSpan n d) :
    ExteriorCoordinatesReal (Pi.basisFun ℂ (Fin (2*d))) (gaussianCovarianceJointCumulant C X) := by
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  apply ExteriorCoordinatesReal.sum
  intro r _
  refine (ExteriorCoordinatesReal.sum _ _ ?_).smul (by simp)
  intro f _
  by_cases hf : Function.Surjective f
  · simp only [if_pos hf]
    rw [List.ofFn_eq_map]
    apply exteriorRealListProd
    intro j
    rw [gaussianOccurrenceLift_jointMoment]
    exact realGaussianFunctional C hC (realGaussianListProd _ X hX)
  · simp only [if_neg hf]
    exact ExteriorCoordinatesReal.zero _

/-- Each complex coefficient of the actual unit-twist first-step term
is fixed by conjugation when the fast and external kernels are real. -/
theorem firstStepFamilyCanonicalSourceSeriesTerm_real_of_kernels
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y : ι)
    (hfast : ∀ x, conj (D.covariance.kernel y x) = D.covariance.kernel y x)
    (hext : ∀ x, conj (D.externalKernel y x) = D.externalKernel y x)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ)
    {d : ℕ} (site : Fin d → ℤ × ℤ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (U : Finset (Fin (2*d))) :
    let z := (monomialBasis d).coord U
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c site i)
    conj z = z := by
  suffices h : ExteriorCoordinatesReal (Pi.basisFun ℂ (Fin (2*d)))
      (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y (fun _ => 1) c site i) by
    exact h U
  unfold firstStepFamilyCanonicalSourceSeriesTerm firstStepFamilyCanonicalSourceCumulant
  apply ExteriorCoordinatesReal.smul ?_ (by simp)
  let S := fun v => (firstTreeCanonicalInputData L T (i.2 v)).2.2
  let e := firstStepFamilyPatchOriginalExternal S D y c site
  apply realGaussianCumulant _ (fun i j => hfast _) _
  intro v
  have hcoef := Complex.conj_eq_iff_re.mp (firstTreeCanonicalInputCoefficient_unit_real Q D.weights (i.2 v))
  rw [← hcoef]
  apply Submodule.smul_mem
  apply realGaussianListProd
  intro x
  apply realGaussianGenerator
  intro j
  dsimp [e, firstStepFamilyPatchOriginalExternal]
  split_ifs <;> apply firstTreeTwoColourVector_real <;> intro k <;> simp [hext]

/-- Reality passes through the full signed series, including the
fermionic sign converting each finite window to the physical order. -/
theorem movingFirstStepSignedKernel_real_of_kernels [LinearOrder FieldOccurrence]
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (y : ι)
    (hfast : ∀ x, conj (D.covariance.kernel y x) = D.covariance.kernel y x)
    (hext : ∀ x, conj (D.externalKernel y x) = D.externalKernel y x)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (A : Finset FieldOccurrence) :
    conj (movingFirstStepSignedKernel Q D L T c sites y A) =
      movingFirstStepSignedKernel Q D L T c sites y A := by
  unfold movingFirstStepSignedKernel
  split_ifs
  · rw [map_mul, Complex.conj_tsum]
    congr 1
    · unfold initialEndpoint_supportSign
      obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign
        (initialEndpoint_windowTuple sites (firstTreeSupportWindowSize sites A)
          (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites A) A))
        ((firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective)
      rw [hσ]
      exact map_intCast _ _
    · exact tsum_congr (fun i => firstStepFamilyCanonicalSourceSeriesTerm_real_of_kernels
        Q D y hfast hext L T c _ i _)
  · exact map_zero _

end TiltedIsing.Impl.RG
