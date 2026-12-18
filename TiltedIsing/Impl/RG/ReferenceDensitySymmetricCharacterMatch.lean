-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityOrderedCharacterMatch
public import TiltedIsing.Impl.RG.ReferenceDensitySymmetricMeasure
import TiltedIsing.Impl.RG.ReferenceDensityCumulantReindex
import Mathlib.Tactic

/-! # The restored Fourier pairing of the symmetrized coefficient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem polarized_permute {m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ)
    (v : (ℤ × ℤ) → ℂ) (J : Fin m → ReferenceDensityTorusSource) (r : ℕ)
    (t : Equiv.Perm (Fin m)) :
    referenceDensityTorusPolarizedCoefficient L hL N v (J ∘ t.symm) r =
      referenceDensityTorusPolarizedCoefficient L hL N v J r := by
  let E := gaussianExpectationLinearMap (referenceDensityTorusFullKernel L hL N)
    (referenceDensityTorusFullKernelDet_ne_zero L hL N)
  let X : Fin m ⊕ₗ Fin r → _ := Sum.elim
    (fun j => referenceDensityTorusSourceInsertion L hL N (J j))
    (fun _ => referenceDensityTorusInteraction L hL N 1 v)
  let e : (Fin m ⊕ₗ Fin r) ≃ (Fin m ⊕ₗ Fin r) := t.sumCongr (Equiv.refl _)
  have hE : E 1 = 1 := by
    dsimp only [E]
    rw [gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hX (i : Fin m ⊕ₗ Fin r) : GrassmannEven (X i) := by
    change Fin m ⊕ Fin r at i
    cases i with
    | inl i => exact (referenceDensityTorusSourceInsertion_even_zeroScalar L hL N (J i)).1
    | inr i => exact (referenceDensityTorusInteraction_even_zeroScalar L hL N 1 v).1
  have he : (X ∘ e.symm) =
      Sum.elim (fun i => referenceDensityTorusSourceInsertion L hL N ((J ∘ t.symm) i))
        (fun _ => referenceDensityTorusInteraction L hL N 1 v) := by
    funext i
    change Fin m ⊕ Fin r at i
    cases i <;> rfl
  let P (Y : Fin m ⊕ₗ Fin r → _) :=
    (firstSourceExternalLogMomentPolynomial
      (fun S : Finset (Fin m ⊕ₗ Fin r) => E ((S.sort (· ≤ ·)).map Y).prod)).coeff
        (firstSourceLabelDegree (Finset.univ : Finset (Fin m ⊕ₗ Fin r)))
  change (r.factorial : ℂ)⁻¹ *
      P (Sum.elim (fun i => referenceDensityTorusSourceInsertion L hL N ((J ∘ t.symm) i))
        (fun _ => referenceDensityTorusInteraction L hL N 1 v)) =
    (r.factorial : ℂ)⁻¹ * P X
  rw [← he]
  dsimp only [P]
  rw [referenceDensityLog_apply E hE, referenceDensityLog_apply E hE]
  rw [referenceDensityCumulant_reindex_of_commute E X e
    (fun i j => (hX i).commute (X j))]

private theorem character_permute {m : ℕ} (L : ℝ) (p : Fin m → ℤ × ℤ)
    (t : Equiv.Perm (Fin m)) (x : (Fin 0 ⊕ Fin m) → ℝ × ℝ) :
    referenceDensityLiftedSourceCharacter L p (x ∘ (Equiv.refl (Fin 0)).sumCongr t) =
      referenceDensityLiftedSourceCharacter L (p ∘ t.symm) x := by
  unfold referenceDensityLiftedSourceCharacter
  apply Fintype.prod_equiv t
  intro j
  simp

/-- Exact cutoff identification for the actual source-symmetrized
coefficient measure and the polarized torus Fourier log. -/
theorem referenceDensitySymmetricCharacterMatch_reflect
    {r m : ℕ} [Nonempty (Fin (r+m))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h+(n : ℤ) = N)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (a : Fin m) :
    let vHat := fun q => ∫ z, v (-z) * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    let ν := referenceUV_torusCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr a)
    let f := referenceDensityLiftedSourceCharacter L p
    let S := (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) *
      (((L : ℂ)^2)^m)⁻¹ * (m.factorial : ℂ) * (-1 : ℂ)^m
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      S * ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) := by
  classical
  intro vHat J ν f S
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let ν' (t : Equiv.Perm (Fin m)) := referenceUV_torusOrderedCoefficient (r := r) L hL v
    (χ ∘ t.symm) α N h n (Sum.inr (t a))
  let g (t : Equiv.Perm (Fin m)) := referenceDensityLiftedSourceCharacter L (p ∘ t.symm)
  have hb (z : (Fin 0 ⊕ Fin m) → ℝ × ℝ) : ‖f z‖ ≤ 1 :=
    (referenceDensityLiftedSourceCharacter_norm L p z).le
  have hRe := referenceDensitySymmetricMeasure_pair_eq_mean (r := r) L hL v χ N h n
    (Sum.inr a) (fun z => (f z).re) (referenceDensityLiftedSourceCharacter_re_measurable L p)
    (fun z => (Complex.abs_re_le_norm (f z)).trans (hb z))
  have hIm := referenceDensitySymmetricMeasure_pair_eq_mean (r := r) L hL v χ N h n
    (Sum.inr a) (fun z => (f z).im) (referenceDensityLiftedSourceCharacter_im_measurable L p)
    (fun z => (Complex.abs_im_le_norm (f z)).trans (hb z))
  have ha (t : Equiv.Perm (Fin m)) :
      ((Equiv.refl (Fin 0)).sumCongr t) (Sum.inr a) = Sum.inr (t a) := rfl
  have hRe' : (∫ᵛ z, (f z).re ∂•ν) = (m.factorial : ℂ)⁻¹ *
      ∑ t, ∫ᵛ z, (g t z).re ∂•(ν' t) := by
    simpa only [f, g, ν, ν', α, character_permute, ha] using hRe
  have hIm' : (∫ᵛ z, (f z).im ∂•ν) = (m.factorial : ℂ)⁻¹ *
      ∑ t, ∫ᵛ z, (g t z).im ∂•(ν' t) := by
    simpa only [f, g, ν, ν', α, character_permute, ha] using hIm
  have ht (t : Equiv.Perm (Fin m)) :
      referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
        S * ((∫ᵛ z, (g t z).re ∂•(ν' t)) + Complex.I * ∫ᵛ z, (g t z).im ∂•(ν' t)) := by
    have ht' := referenceDensityOrderedCharacterMatch_reflect (r := r) L hL N h n hupper hIR
      v hv (χ ∘ t.symm) (p ∘ t.symm) (t a)
    have hsum : (∑ i, (p ∘ t.symm) i) = ∑ i, p i := Equiv.sum_comp t.symm p
    dsimp only at ht'
    rw [hsum] at ht'
    exact (polarized_permute L hL N vHat J r t).symm.trans ht'
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  let D (t : Equiv.Perm (Fin m)) :=
    (∫ᵛ z, (g t z).re ∂•(ν' t)) + Complex.I * ∫ᵛ z, (g t z).im ∂•(ν' t)
  have hmean : (∫ᵛ z, (f z).re ∂•ν) + Complex.I * ∫ᵛ z, (f z).im ∂•ν =
      (m.factorial : ℂ)⁻¹ * ∑ t, D t := by
    rw [hRe', hIm', mul_left_comm Complex.I, ← mul_add]
    simp only [D, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hmean]
  let Q := referenceDensityTorusPolarizedCoefficient L hL N vHat J r
  calc
    Q = (m.factorial : ℂ)⁻¹ * ∑ _ : Equiv.Perm (Fin m), Q := by
      simp [Fintype.card_perm, ← mul_assoc, inv_mul_cancel₀ hm]
    _ = (m.factorial : ℂ)⁻¹ * ∑ t, S * D t := by
      congr 1
      exact Finset.sum_congr rfl fun t _ => ht t
    _ = _ := by rw [← Finset.mul_sum, mul_left_comm]

/-- The even case of `referenceDensitySymmetricCharacterMatch_reflect`. -/
theorem referenceDensitySymmetricCharacterMatch
    {r m : ℕ} [Nonempty (Fin (r+m))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (h : ℤ) (n : ℕ) (hupper : h+(n : ℤ) = N)
    (hIR : ∀ k, referenceDensityScaleCutoff L h k = 0)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (heven : ∀ z, v (-z) = v z) (χ : Fin m → Bool) (p : Fin m → ℤ × ℤ) (a : Fin m) :
    let vHat := fun q => ∫ z, v z * referenceDensityTorusCharacter L q z
    let J : Fin m → ReferenceDensityTorusSource := fun j => {⟨χ j, p j, 1⟩}
    let ν := referenceUV_torusCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr a)
    let f := referenceDensityLiftedSourceCharacter L p
    let S := (if ∑ j, p j = 0 then (L : ℂ)^2 else 0) *
      (((L : ℂ)^2)^m)⁻¹ * (m.factorial : ℂ) * (-1 : ℂ)^m
    referenceDensityTorusPolarizedCoefficient L hL N vHat J r =
      S * ((∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν) := by
  have H := referenceDensitySymmetricCharacterMatch_reflect (r := r) L hL N h n hupper hIR v hv
    χ p a
  simp only [heven] at H
  exact H

end TiltedIsing.Impl.RG
