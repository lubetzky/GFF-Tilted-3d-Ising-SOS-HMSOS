-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareScalarReadout
import TiltedIsing.Impl.RG.ReferenceUVQuadraticScalarPairing
import Mathlib.Tactic

/-! # Free cutoff error in the translated quadratic test norm -/

public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace TiltedIsing.Impl.RG

private theorem translatedScalarTest_taylor
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ)
    (hF : ContDiff ℝ 2 (F ∘ referenceUV_toSquareTorus L))
    (A : ℝ) (hA : ∀ x, ‖iteratedFDeriv ℝ 2 (F ∘ referenceUV_toSquareTorus L) x‖ ≤ A)
    (z : ReferenceUVSquareTorus L) (e : Bool) :
    ∃ a : (ℝ × ℝ) →L[ℝ] ℂ, ∀ x,
      ‖referenceUV_torusScalarTest L F z e (referenceUV_toSquareTorus L x) -
        referenceUV_torusScalarTest L F z e (referenceUV_toSquareTorus L 0) - a x‖ ≤ A*‖x‖^2 := by
  let Q := referenceUV_toSquareTorus L
  let G := F ∘ Q
  let b := referenceUV_squareCellLift L z
  let a := fderiv ℝ G b
  have hz : Q b = z := referenceUV_squareCellLift_quotient L z
  have he₁ (x : ℝ × ℝ) : referenceUV_torusScalarTest L F z false (Q x) = G (b+x) := by
    unfold referenceUV_torusScalarTest G
    change F (z+Q x) = F (Q (b+x))
    rw [show Q (b+x) = Q b+Q x from rfl, hz]
  have he₂ (x : ℝ × ℝ) : referenceUV_torusScalarTest L F z true (Q x) = G (b+(-x)) := by
    unfold referenceUV_torusScalarTest G
    change F (z+(-Q x)) = F (Q (b+(-x)))
    rw [show Q (b+(-x)) = Q b+(-Q x) from rfl, hz]
  cases e
  · refine ⟨a,fun x => ?_⟩
    rw [he₁, he₁, add_zero]
    exact referenceUV_quadraticTest_taylorBound G hF A hA b x
  · refine ⟨-a,fun x => ?_⟩
    rw [he₂, he₂, neg_zero, add_zero]
    have h := referenceUV_quadraticTest_taylorBound G hF A hA b (-x)
    simpa only [a, map_neg, norm_neg, ContinuousLinearMap.neg_apply] using h

/-- The translated and reflected zeroth-order tests inherit the same
uniform two-moment cutoff error, including both chirality channels. -/
theorem referenceUV_torusTestedScalarDifferenceOrderMass_zero_le
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C > 0, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
      (hh : 0 ≤ h) (hM : h+((n+p:ℕ):ℤ) ≤ M) (hstop : cstar ≤ L*(2 : ℝ)^h)
      (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
      (hF : Continuous F) (hF' : ContDiff ℝ 2 (F ∘ referenceUV_toSquareTorus L))
      (A : ℝ) (hA : 0 ≤ A) (hess : ∀ x, ‖iteratedFDeriv ℝ 2 (F ∘ referenceUV_toSquareTorus L) x‖ ≤ A),
      referenceUV_torusTestedScalarDifferenceOrderMass 0 L hL M h (n+p) n v F ≤
        4*ENNReal.ofReal (A*C*((2 : ℝ)^(h+(n:ℤ)))⁻¹^2) := by
  obtain ⟨C,hC,H⟩ := referenceUV_spatialBubblePairing_cutoff_of_taylorBound cstar hcstar
  refine ⟨C,hC,?_⟩
  intro L _ hL M h n p hh hM hstop v F hv hev hF hF' A hA hess
  classical
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let B := ContinuousLinearMap.mul ℝ ℂ
  let Q := referenceUV_toSquareTorus L
  let S (χ : Fin 2 → Bool) (i : ℕ) :=
    referenceUV_torusScalarDisplacementCoefficient 0 L hL M h i v χ j
  let K := ENNReal.ofReal (A*C*((2 : ℝ)^(h+(n:ℤ)))⁻¹^2)
  have hχ (χ : Fin 2 → Bool) : referenceUV_torusScalarTestNorm L F (S χ (n+p)-S χ n) ≤ K := by
    refine iSup_le fun z => iSup_le fun e => ?_
    let f := referenceUV_torusScalarTest L F z e
    have hf : Continuous f := by
      cases e <;> unfold f referenceUV_torusScalarTest <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hF.comp (continuous_const.add continuous_id)
      · exact hF.comp (continuous_const.add continuous_neg)
    let α : Fin 0 → Bool × Bool := Fin.elim0
    have hFin (i : ℕ) : IsFiniteMeasure (S χ i).variation := by
      unfold S referenceUV_torusScalarDisplacementCoefficient
      have := referenceUV_torusCoefficient_finiteVariation (r := 0) L hL v χ α M h i j
      infer_instance
    have := hFin (n+p)
    have := hFin n
    have hfi (i : ℕ) : (S χ i).Integrable f := by
      have := hFin i
      exact referenceUV_torusScalarTest_integrable L F hF _ z e
    have he (i : ℕ) :
        (∫ᵛ x, f x ∂[B; S χ i]) = if χ 0 = χ 1 then
          (2 : ℂ)⁻¹*referenceUV_spatialBubblePairing L hL M h i (χ 0) (f ∘ Q) else 0 :=
      referenceUV_torusBareScalar_displacement_pair L hL M h i v hv hev χ α j f hf
    change ‖∫ᵛ x, f x ∂[B; S χ (n+p)-S χ n]‖ₑ ≤ K
    rw [VectorMeasure.integral_sub_vectorMeasure (hfi (n+p)) (hfi n), he, he]
    split_ifs
    · rw [← mul_sub, enorm_mul]
      have hs : ‖((2 : ℂ)⁻¹)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, norm_inv, Complex.norm_two, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      refine (mul_le_of_le_one_left' hs).trans ?_
      obtain ⟨a,ht⟩ := translatedScalarTest_taylor L F hF' A hess z e
      have hQ : Continuous Q :=
        ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
          ((AddCircle.continuous_mk' L).comp continuous_snd)
      have h := H L hL M M h n p (χ 0) (f ∘ Q) a A hh (by omega) hM hstop
        (hf.comp hQ) hA (fun x _ => ht x)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h
    · simp
  unfold referenceUV_torusTestedScalarDifferenceOrderMass
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, K := Finset.sum_le_sum fun χ _ => hχ χ
    _ = _ := by simp [K, nsmul_eq_mul]

end TiltedIsing.Impl.RG
