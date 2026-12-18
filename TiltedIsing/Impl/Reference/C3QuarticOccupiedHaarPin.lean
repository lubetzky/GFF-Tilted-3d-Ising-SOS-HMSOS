-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
import TiltedIsing.Impl.RG.ReferencePlanarHistoryHaarPin

/-! # Pinning the common translation in an occupied history -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A bounded joint test of restored input measures loses one Haar
translation when the test has the input-slot image character and
is invariant under a common real translation. Even input degrees
ensure that changing the lift of a whole vertex has sign one. -/
theorem packet7C3_occupiedRestoredPair_eq_area_mul_pinned_of_translation
    {n : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (root : Fin (n+1)) {f q : Fin (n+1) → ℕ}
    (hf : ∀ i, Even (f i))
    (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (hImage : ∀ x (γ : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℤ × ℤ), F (fun i k => x i k + referenceUV_imageDisplacement L (γ i k)) =
      (∏ i, referenceUV_liftSign (γ i)) * F x)
    (hTranslate : ∀ x (y : ℝ × ℝ), F (fun i k => x i k + y) = F x) :
    let T := ReferenceUVSquareTorus L
    let I := {i : Fin (n+1) // i ≠ root}
    let Z (z : I → T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, F x ∂[M; referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (μ i))]) =
      (L : ℂ)^2 * ∫ᵛ x, (∫ z, F (fun i k => x i k + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure T))) ∂[M; referenceUV_coefficientProduct μ] := by
  classical
  intro T I Z M
  let X := ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ
  let τ := referenceUV_coefficientProduct μ
  let φ (x : X) (z : Fin (n+1) → T) := F (fun i k => x i k + referenceUV_squareCellLift L (z i))
  let R (x : X) := ∫ z, F (fun i k => x i k + Z z i)
    ∂Measure.pi (fun _ : I => (volume : Measure T))
  have hChar (γ : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℤ × ℤ) :
      (∏ i, referenceUV_liftSign (γ i)) * (∏ i, referenceUV_liftSign (γ i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases referenceUV_wrapSign_one_or_neg_one (γ i) with h | h <;> simp [h]
  have hEven (a : Fin (n+1) → ℤ × ℤ) :
      (∏ i, referenceUV_liftSign (fun _ : Fin (f i) ⊕ Fin (q i) => a i)) = 1 := by
    apply Finset.prod_eq_one
    intro i _
    simp only [referenceUV_liftSign, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    obtain ⟨k,hk⟩ := hf i
    rw [hk, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
  have hJoint (x : X) (z : Fin (n+1) → T) (t : T) : φ x (fun i => z i + t) = φ x z := by
    let u i := referenceUV_squareCellLift L (z i)
    let v := referenceUV_squareCellLift L t
    let u' i := referenceUV_squareCellLift L (z i + t)
    have hQ i : referenceUV_toSquareTorus L (u' i) = referenceUV_toSquareTorus L (u i + v) := by
      rw [show referenceUV_toSquareTorus L (u' i) = z i + t from referenceUV_squareCellLift_quotient L _]
      change z i + t = referenceUV_toSquareTorus L (u i) + referenceUV_toSquareTorus L v
      rw [show referenceUV_toSquareTorus L (u i) = z i from referenceUV_squareCellLift_quotient L _,
        show referenceUV_toSquareTorus L v = t from referenceUV_squareCellLift_quotient L _]
    let a i := referenceUV_liftImageIndex L (u i + v) (u' i)
    have he i : u' i = u i + v + referenceUV_imageDisplacement L (a i) :=
      referenceUV_add_image_of_quotient_eq L _ _ (hQ i)
    have hEq : (fun i k => x i k + u' i) =
        (fun i k => (x i k + u i + v) + referenceUV_imageDisplacement L (a i)) := by
      funext i k
      rw [he, ← add_assoc, ← add_assoc]
    change F (fun i k => x i k + u' i) = F (fun i k => x i k + u i)
    rw [hEq, hImage, hEven, one_mul, hTranslate]
  have hPinned (x : X) :
      (∫ z : Fin (n+1) → T, F (fun i => referenceUV_restoreLift L (z i,x i)) *
        (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages L (z i,x i)))
        ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure T))) = (L : ℂ)^2 * R x := by
    have hφ : Measurable (φ x) :=
      hF.comp (Measurable.of_eval fun i => Measurable.of_eval fun k =>
        measurable_const.add ((referenceUV_squareCellLift_measurable L).comp (measurable_pi_apply i)))
    calc
      _ = ∫ z, φ x z ∂Measure.pi (fun _ : Fin (n+1) => (volume : Measure T)) := by
        apply integral_congr_ae
        filter_upwards with z
        let γ i := referenceUV_restoreLiftImages L (z i,x i)
        have hLift : (fun i => referenceUV_restoreLift L (z i,x i)) =
            (fun i k => x i k + referenceUV_squareCellLift L (z i) +
              referenceUV_imageDisplacement L (γ i k)) := by
          funext i k
          exact referenceUV_restoreLift_apply_eq_add_image L (z i,x i) k
        rw [hLift, hImage, mul_right_comm, hChar, one_mul]
      _ = _ := referencePlanar_squareTorus_integral_eq_area_mul_pinned L hL root
        (φ x) hφ B (fun _ => hB _) (hJoint x)
  rw [referencePlanar_restoredCoefficientProduct_complexPair L μ F hF B hB]
  calc
    _ = ∫ᵛ x, (L : ℂ)^2 * R x ∂[M; τ] := by
      apply VectorMeasure.integral_congr_ae
      exact Filter.Eventually.of_forall hPinned
    _ = _ := by
      change (∫ᵛ x, (L : ℂ)^2 * R x ∂[M; τ]) = (L : ℂ)^2 * ∫ᵛ x, R x ∂[M; τ]
      simp only [← Complex.ofReal_pow, ← Complex.real_smul, VectorMeasure.integral_fun_smul]

end TiltedIsing.Impl.Reference
