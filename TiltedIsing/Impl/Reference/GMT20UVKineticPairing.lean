-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVFourierMesh
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # The pinned displacement Fourier test of a two-point coefficient -/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory
open scoped BigOperators

private theorem kineticMode_phase_add_image (L : ℝ) (hL : 0 < L)
    (n a : ℤ × ℤ) (x : ℝ × ℝ) :
    twoPointFourierPhase (adaptedMode L n) (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a * twoPointFourierPhase (adaptedMode L n) x := by
  have hm : referenceDensityShellMomentum L n = adaptedMode L n := rfl
  have hphase (u : ℝ × ℝ) : twoPointFourierPhase (adaptedMode L n) u =
      Complex.exp (referenceDensityTorusRawFourierPhase L n (-u)) := by
    unfold twoPointFourierPhase referenceDensityTorusRawFourierPhase dot
    rw [hm, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring_nf
  rw [hphase, hphase, neg_add]
  have hi : -(referenceUV_imageDisplacement L a) =
      (L * ((-a).1 : ℝ), L * ((-a).2 : ℝ)) := by
    simp [referenceUV_imageDisplacement, mul_neg]
  rw [hi, referenceTorus_rawPhase_add_image L hL]
  congr 1
  simp only [referenceDensityTorusImageSign, Prod.fst_neg, Prod.snd_neg]
  simp only [← neg_add, even_neg]

/-- The common Haar translation and the two fermion wrap signs cancel
exactly in the diagonal antiperiodic two-point Fourier test. The pinned
displacement carries no factor of the period after dividing by the area. -/
theorem restoredTwoPointFourier_eq_area_mul_pinned
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (n : ℤ × ℤ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let displacement := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
    (∫ᵛ y, twoPointFourierPhase (adaptedMode L n) (displacement y)
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]) =
      (L : ℂ)^2 * twoPointFourier (μ.map displacement) (adaptedMode L n) := by
  intro displacement
  let B := ContinuousLinearMap.mul ℝ ℂ
  let q := adaptedMode L n
  let F := fun y => twoPointFourierPhase q (displacement y)
  have hD : Measurable displacement := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hPhase : Continuous (twoPointFourierPhase q) := by unfold twoPointFourierPhase dot; fun_prop
  have hn (x : ℝ × ℝ) : ‖twoPointFourierPhase q x‖ = 1 := by
    simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hF : Measurable F := hPhase.measurable.comp hD
  have hFn (y) : ‖F y‖ ≤ 1 := (hn (displacement y)).le
  have hs (a : ReferenceUVSquareTorus L) (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      F (referenceUV_restoreLift L (a,y)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y)) = F y := by
    let i₀ : Fin 2 ⊕ Fin 0 := .inl 0
    let i₁ : Fin 2 ⊕ Fin 0 := .inl 1
    let A := referenceUV_restoreLiftImages L (a,y)
    have hdisp : displacement (referenceUV_restoreLift L (a,y)) =
        displacement y + referenceUV_imageDisplacement L (A i₁ - A i₀) := by
      dsimp only [displacement]
      rw [referenceUV_restoreLift_apply_eq_add_image L (a,y) i₁,
        referenceUV_restoreLift_apply_eq_add_image L (a,y) i₀]
      ext <;> simp [referenceUV_imageDisplacement, A] <;> ring
    have hsign : referenceDensityTorusImageSign (A i₁ - A i₀) = referenceUV_liftSign A := by
      rw [referenceUV_liftSign, Fin.prod_univ_two]
      have hz (z : ℤ × ℤ) : referenceDensityTorusImageSign z = (-1 : ℂ) ^ (z.1 + z.2) := by
        rw [neg_one_zpow_eq_ite, referenceDensityTorusImageSign]
      simp only [i₀, i₁, hz, Prod.fst_sub, Prod.snd_sub]
      rw [show (A (.inl 1)).1 - (A (.inl 0)).1 + ((A (.inl 1)).2 - (A (.inl 0)).2) =
          ((A (.inl 1)).1 + (A (.inl 1)).2) - ((A (.inl 0)).1 + (A (.inl 0)).2) by ring,
        zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), div_eq_mul_inv, mul_comm,
        neg_one_zpow_eq_ite (n := (A (.inl 0)).1 + (A (.inl 0)).2)]
      split_ifs <;> simp

    rw [show F (referenceUV_restoreLift L (a,y)) =
      twoPointFourierPhase q (displacement (referenceUV_restoreLift L (a,y))) from rfl,
      hdisp, kineticMode_phase_add_image L hL, hsign]
    calc
      _ = (referenceUV_liftSign A * referenceUV_liftSign A) * F y := by dsimp only [F]; ring
      _ = F y := by
        rcases referenceUV_wrapSign_one_or_neg_one A with ha | ha <;> simp [ha]
  have harea : (∫ _ : ReferenceUVSquareTorus L, (1 : ℂ)) = (L : ℂ)^2 := by
    change (∫ _ : AddCircle L × AddCircle L, (1 : ℂ)
      ∂(volume : Measure (AddCircle L)).prod volume) = _
    calc
      _ = (∫ _ : AddCircle L, (1 : ℂ)) * (∫ _ : AddCircle L, (1 : ℂ)) := by
        simpa using integral_prod_mul (μ := (volume : Measure (AddCircle L))) (ν := volume)
          (fun _ : AddCircle L => (1 : ℂ)) (fun _ : AddCircle L => (1 : ℂ))
      _ = _ := by simp [measureReal_def, hL.le, pow_two]
  change (∫ᵛ y, F y ∂[B; referenceUV_restoreCoefficient L μ]) =
    (L : ℂ)^2 * twoPointFourier (μ.map displacement) q
  rw [referenceUV_restoreCoefficient_complexPair L μ F hF 1 hFn]
  simp_rw [hs]
  have hconst (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      (∫ _ : ReferenceUVSquareTorus L, F y) = L^2 • F y := by
    rw [← Complex.ofReal_pow] at harea
    rw [integral_const] at harea ⊢
    change ((volume : Measure (ReferenceUVSquareTorus L)).real Set.univ : ℂ) * 1 =
      ((L^2 : ℝ) : ℂ) at harea
    exact congrArg (fun t : ℝ => t • F y) (Complex.ofReal_injective (by simpa only [mul_one] using harea))
  simp_rw [hconst]
  rw [VectorMeasure.integral_fun_smul, Complex.real_smul, Complex.ofReal_pow, twoPointFourier,
    VectorMeasure.integral_map hD hPhase.aestronglyMeasurable
      (Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall hFn))]

end TiltedIsing.Impl.Reference.GMT20Parameters

