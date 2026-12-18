-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBBFPushforward
public import TiltedIsing.Impl.RG.ReferencePlanarShellMass
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # Splitting the signed BBF history defect -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- On the common translation chart the signed density difference
splits into a changed tree product with the planar residual, and a
changed residual with the torus tree product. The common Wick signs
and retained-word coefficient are kept through the subtraction. -/
theorem referencePlanar_markedDensity_sub_le
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (T P : Matrix (Fin q) (Fin q) ℂ) :
    let L (C : Matrix (Fin q) (Fin q) ℂ) := contractionCovarianceProduct C H
    let J (C : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex C t H).det
    let A := (monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)
    ‖referenceUV_markedDensity a id id e T u S H -
      referenceUV_markedDensity a id id e P u S H‖ ≤
      (‖L T - L P‖ * ‖J P‖ + ‖L T‖ * ‖J T - J P‖) * ‖A‖ := by
  intro L J A
  let σ := a.wickSign * (contractionHistorySign H : ℂ)
  have hσ : ‖σ‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    simp only [σ, hε, norm_mul, firstTree_unitSign_norm, mul_one]
  have hD (C : Matrix (Fin q) (Fin q) ℂ) :
      referenceUV_markedDensity a id id e C u S H = σ * (L C * J C) * A := by
    simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul, L, J, A, σ]
    ring
  rw [hD, hD, ← sub_mul, ← mul_sub, norm_mul, norm_mul, hσ, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [show L T * J T - L P * J P =
    (L T - L P) * J P + L T * (J T - J P) by ring]
  simpa only [norm_mul] using norm_add_le ((L T - L P) * J P) (L T * (J T - J P))

/-- The residual of a planar shell costs one Gram factor per
uncontracted pair on the entire translation domain. -/
theorem referencePlanar_shellResidualIntegral_le :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : ℤ)
      {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
      (S : Finset (ForestPair V)) (b w : Fin q → V) (H : ContractionHistory q S.toList.length)
      (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ),
    let P : Matrix (Fin q) (Fin q) ℂ := fun i j => if χ i = ψ j then
      -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
        (-(x i - y j)) else 0
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w P t H).det‖ ≤ (B * (2 : ℝ)^h) ^ (q-S.toList.length) := by
  obtain ⟨B, hB, hGram⟩ := referencePlanar_shellOccurrence_uniform_gram
  refine ⟨B, hB, ?_⟩
  intro h V _ _ q S b w H χ ψ x y P
  obtain ⟨U, W, hUW, hU, hW⟩ := hGram h q χ ψ x y
  have hP : P = fun i j => inner ℂ (U i) (W j) := Matrix.ext hUW
  rw [hP]
  refine (firstTreeResidualIntegral_le S b w U W H).trans ?_
  let m := q - S.toList.length
  let D := B * (2 : ℝ)^h
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _ : Fin m, √D) * (∏ _ : Fin m, √D) := by
      apply mul_le_mul
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hU _)
      · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hW _)
      · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
      · exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
      rw [Real.mul_self_sqrt (show 0 ≤ D by unfold D; positivity)]

/-- For the planar history, the whole-plane Gram bound can be applied
before restricting to the central or noncentral tree chart. -/
theorem referencePlanar_shellMarkedDensity_le :
    ∃ B : ℝ, 0 < B ∧ ∀ (h : ℤ)
      {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
      (a : GaussianOccurrenceFamily V (q+q+n))
      (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
      (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
      (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ),
    let P : Matrix (Fin q) (Fin q) ℂ := fun i j => if χ i = ψ j then
      -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h (χ i))
        (-(x i - y j)) else 0
    ‖referenceUV_markedDensity a id id e P u S H‖ ≤
      (‖contractionCovarianceProduct P H‖ * (B * (2 : ℝ)^h) ^ (q-S.toList.length)) *
        ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖ := by
  obtain ⟨B, hB, hb⟩ := referencePlanar_shellResidualIntegral_le
  refine ⟨B, hB, ?_⟩
  intro h V _ _ q n d a e u S H χ ψ x y P
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    norm_mul, hwick, firstTree_unitSign_norm, mul_one, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (hb h S a.blackVertex a.whiteVertex H χ ψ x y) (norm_nonneg _)

end TiltedIsing.Impl.RG
