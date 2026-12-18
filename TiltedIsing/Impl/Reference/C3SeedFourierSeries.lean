-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPreparedFourier
public import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Evaluation in coupling of the pinned retained Fourier sum -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem seedPair_complex_smul {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (F : X → ℂ) (hF : μ.Integrable F) (z : ℂ) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; z • μ]) =
      z * (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let A := B ∘L B z
  have hscaled : (z • μ).Integrable F := by
    change Integrable F (z • μ).variation
    rw [VectorMeasure.variation_smul]
    exact hF.smul_measure (by simp)
  have htrans : (z • μ).transpose B = μ.transpose A := by
    ext S hS x
    simp only [transpose_eq_cbmApplyMeasure, cbmApplyMeasure_apply,
      smul_apply, A, B, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    ring
  calc
    _ = ∫ᵛ x, F x ∂[A; μ] := by
      rw [VectorMeasure.integral_eq_setToFun_transpose hscaled,
        VectorMeasure.integral_eq_setToFun_transpose hF]
      have hCongr (ν ν' : VectorMeasure X (ℂ →L[ℝ] ℂ)) (h : ν = ν')
          (hν : DominatedFinMeasAdditive ν.variation ν 1)
          (hν' : DominatedFinMeasAdditive ν'.variation ν' 1) :
          setToFun ν.variation ν hν F = setToFun ν'.variation ν' hν' F := by
        subst ν'
        rfl
      exact hCongr _ _ htrans _ _
    _ = ∫ᵛ x, (z * F x) ∂[B; μ] := (VectorMeasure.integral_continuousLinearMap_comp hF).symm
    _ = _ := referenceUV_pair_const_mul μ F hF z

/-- The finite signed permutation sum commutes with the absolutely
evaluated coupling series. The bound is in variation on the original
pinned carriers, so the same inputs can be used in the volume limit. -/
theorem packet7C3RetainedFourier_hasSum_of_orderMass
    {f : ℕ} (T : ℝ) (n : Fin f → ℤ × ℤ) (β : Fin f → Bool × Bool) (u : ℂ)
    (U : (Fin f → Bool × Bool) → ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ b r, IsFiniteMeasure (U b r).variation)
    (hMass : ∀ b, (∑' r : ℕ, (u^(r+1) • U b r).variation univ) ≠ ⊤) :
    let W b := referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • U b r) (hMass b)
    HasSum (fun r => u^(r+1) * ∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
      ∫ᵛ x, packet7C3RetainedFourierPhase T (n ∘ π) (fun k => (β (π k)).2) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; U (β ∘ π) r])
      (∑ π : Equiv.Perm (Fin f), (π.sign : ℂ) *
        ∫ᵛ x, packet7C3RetainedFourierPhase T (n ∘ π) (fun k => (β (π k)).2) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; W (β ∘ π)]) := by
  intro W
  let X := (Fin f ⊕ Fin 0) → ℝ × ℝ
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (π : Equiv.Perm (Fin f)) : X → ℂ :=
    packet7C3RetainedFourierPhase T (n ∘ π) (fun k => (β (π k)).2)
  have hF (π : Equiv.Perm (Fin f)) : Measurable (F π) := by
    unfold F packet7C3RetainedFourierPhase
    apply Finset.measurable_prod
    intro i _
    have hc : Continuous (fun x : ℝ × ℝ => Complex.exp
        (referenceDensityTorusRawFourierPhase T (n (π i))
          (packet7C3RetainedPhaseSign (β (π i)).2 • x))) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    exact hc.measurable.comp (measurable_pi_apply _)
  have hnorm (π : Equiv.Perm (Fin f)) (x : X) : ‖F π x‖ = 1 := by
    unfold F packet7C3RetainedFourierPhase
    rw [norm_prod]
    simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one]
  let V (π : Equiv.Perm (Fin f)) (r : ℕ) := u^(r+1) • U (β ∘ π) r
  have hTerms (π : Equiv.Perm (Fin f)) :
      HasSum (fun r => (π.sign : ℂ) * (∫ᵛ x, F π x ∂[B; V π r]))
        ((π.sign : ℂ) * (∫ᵛ x, F π x ∂[B; W (β ∘ π)])) := by
    have hm (r : ℕ) : (∫⁻ x, ‖F π x‖ₑ ∂(V π r).variation) = (V π r).variation univ := by
      have hEnorm (x : X) : ‖F π x‖ₑ = 1 := by
        rw [← ofReal_norm, hnorm, ENNReal.ofReal_one]
      simp only [hEnorm, lintegral_one]
    exact (packet7C3Seed_test_hasSum (V π) (hMass (β ∘ π)) (F π) (hF π)
      (by simp only [hm]; exact hMass (β ∘ π))).mul_left _
  have hsum := hasSum_sum (s := Finset.univ) (fun π _ => hTerms π)
  refine HasSum.congr_fun hsum fun r => ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  let finiteCoeff := hU (β ∘ π) r
  have hi : (U (β ∘ π) r).Integrable (F π) :=
    Integrable.of_bound (hF π).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (hnorm π x).le)
  have h := seedPair_complex_smul (U (β ∘ π) r) (F π) hi (u^(r+1))
  change (u^(r+1) * ((π.sign : ℂ) * (∫ᵛ x, F π x ∂[B; U (β ∘ π) r]))) =
    (π.sign : ℂ) * (∫ᵛ x, F π x ∂[B; V π r])
  rw [show V π r = u^(r+1) • U (β ∘ π) r from rfl, h]
  exact mul_left_comm _ _ _

end TiltedIsing.Impl.Reference
