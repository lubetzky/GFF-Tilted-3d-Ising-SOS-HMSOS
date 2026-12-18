-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularTranslation
import all TiltedIsing.Impl.Reference.C3AnnularTranslation
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # Pinning the second position of a finite two-mark cumulant -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem translation_cumulant
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (y : ℝ × ℝ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) → ℂ)
    (X : V → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let T := packet7C3Translation L hL M y
    let E := referenceUV_externalSubstitution (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _)
    gaussianCovarianceJointCumulant (Matrix.diagonal c) (fun i => E (ExteriorAlgebra.map T (X i))) =
      ExteriorAlgebra.map T (gaussianCovarianceJointCumulant (Matrix.diagonal c) (fun i => E (X i))) := by
  classical
  intro n T E
  let θ (i : Fin n) := referenceDensityTorusRawFourierPhase L
    (referenceDensityTorusDecode L hL M i).2.val y
  let B := fun i j : Fin n => if i = j then Complex.exp (θ i) else 0
  let W := fun i j : Fin n => if i = j then Complex.exp (-θ i) else 0
  have hT : firstStepGaussianLinearGeneratorMap B W = T := by
    apply colourGen_ext
    · intro i
      simp only [firstStepGaussianLinearGeneratorMap_black, B, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact (translation_black L hL M y i).symm
    · intro i
      simp only [firstStepGaussianLinearGeneratorMap_white, W, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact (translation_white L hL M y i).symm
  have hC : (Matrix.of fun i j => ∑ a, ∑ b, B i a * Matrix.diagonal c a b * W j b) =
      Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, B, W, ite_mul, mul_ite, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, mul_right_comm, ← Complex.exp_add,
        add_neg_cancel, Complex.exp_zero, one_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hE (A : Algebra n) :
      E (ExteriorAlgebra.map T A) =
        ExteriorAlgebra.map (T.prodMap (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _))
          (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap T) (E A)) := by
    simp only [E, referenceUV_externalSubstitution, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 2
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      LinearMap.id_apply, LinearMap.prodMap_apply, Prod.mk_add_mk, add_zero, zero_add]
    change (T v, T v) = (T ((v, (0 : GeneratorSpace n)) + (0, v)).1,
      T ((v, (0 : GeneratorSpace n)) + (0, v)).2)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  simp_rw [hE, ← hT]
  rw [referenceUV_covarianceCumulant_linear, hC, gaussianCovarianceJointCumulant_map_external]

/-- The ordered finite logarithm coefficient of two independently
labelled point densities with the ordinary Fourier interaction. -/
@[expose] noncomputable def packet7C3TwoMarkCumulant
    (r : ℕ) (L : ℝ) (hL : 0 < L) (M : ℕ) (v : (ℤ × ℤ) → ℂ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) → ℂ)
    (ω : Fin 2 → Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  gaussianCovarianceJointCumulant (Matrix.diagonal c)
    (fun i => referenceUV_externalSubstitution LinearMap.id
      (Fin.addCases (fun _ : Fin r => referenceDensityTorusInteraction L hL M 1 v)
        (fun a : Fin 2 => referenceUV_densityOnTorus L hL M (ω a) (![z.1, z.2] a)) i))

/-- Simultaneous translation of the two source positions acts on the
retained exterior polynomial by the full signed Fourier translation. -/
theorem packet7C3_twoMarkCumulant_translate
    (r : ℕ) (L : ℝ) (hL : 0 < L) (M : ℕ) (v : (ℤ × ℤ) → ℂ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) → ℂ)
    (ω : Fin 2 → Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L)
    (y : ℝ × ℝ) :
    packet7C3TwoMarkCumulant r L hL M v c ω
        (z.1 + referenceUV_toSquareTorus L y, z.2 + referenceUV_toSquareTorus L y) =
      ExteriorAlgebra.map (packet7C3Translation L hL M y)
        (packet7C3TwoMarkCumulant r L hL M v c ω z) := by
  unfold packet7C3TwoMarkCumulant
  rw [← translation_cumulant L hL M y c]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Fin.addCases_left, packet7C3_translation_interaction]
  · intro a
    fin_cases a <;>
      simp [packet7C3_translation_densityOnTorus]

/-- Moving the second insertion to the origin contributes the product of
the translation phases of the actual exterior coordinate. The lift is
the central square representative of the second source. -/
theorem packet7C3_twoMarkCumulant_coord_pin
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (v : (ℤ × ℤ) → ℂ)
    (c : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) → ℂ)
    (ω : Fin 2 → Bool) (u : Finset (Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let y := referenceUV_squareCellLift L z.2
    (monomialBasis _).coord u (packet7C3TwoMarkCumulant r L hL M v c ω z) =
      (∏ i ∈ u, packet7C3TranslationWeight L hL M y i) *
        (monomialBasis _).coord u (packet7C3TwoMarkCumulant r L hL M v c ω (z.1-z.2, 0)) := by
  intro y
  have h := packet7C3_twoMarkCumulant_translate r L hL M v c ω (z.1-z.2, 0) y
  rw [referenceUV_squareCellLift_quotient L z.2] at h
  simp only [sub_add_cancel, zero_add, Prod.eta] at h
  rw [h, packet7C3Translation, initialEndpoint_diagonal_coordinate]

end TiltedIsing.Impl.Reference
