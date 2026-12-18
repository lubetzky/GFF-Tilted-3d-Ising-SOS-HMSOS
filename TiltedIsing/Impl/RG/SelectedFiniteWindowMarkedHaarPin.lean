-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
import TiltedIsing.Impl.RG.ReferencePlanarHistoryHaarPin
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair

/-! # Signed common translation for marked finite-window histories -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The common Haar translation of a marked restored history contributes
one torus area. Source slots use periodic images, and each incoming field
slot contributes its antiperiodic character. -/
theorem packet8_markedRestoredHistory_pair_eq_pinned
    {n : ℕ} {f m : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (root : Fin (n+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ y (k : ∀ i, Fin (f i) ⊕ Fin (m i) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))) * F y)
    (hTrans : ∀ y (t : ℝ × ℝ), F (fun i l => y i l + t) = F y) :
    let I := {i : Fin (n+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, F y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * F (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  classical
  intro I Z M
  rw [referencePlanar_restoredCoefficientProduct_complexPair T U F hF B hB]
  congr 1
  funext y
  let G := ReferenceUVSquareTorus T
  let φ (z : Fin (n+1) → G) := F (fun i l => y i l + referenceUV_squareCellLift T (z i))
  have hφ : Measurable φ :=
    hF.comp (Measurable.of_eval fun i => Measurable.of_eval fun l =>
      measurable_const.add ((referenceUV_squareCellLift_measurable T).comp (measurable_pi_apply i)))
  have hsign (z : Fin (n+1) → G) :
      F (fun i => referenceUV_restoreLift T (z i, y i)) *
        (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i))) = φ z := by
    let k (i : Fin (n+1)) (l : Fin (f i) ⊕ Fin (m i)) :=
      referenceUV_restoreLiftImages T (z i, y i) l
    have hlift : (fun i => referenceUV_restoreLift T (z i,y i)) =
        fun i l => y i l + referenceUV_squareCellLift T (z i) +
          referenceUV_imageDisplacement T (k i l) :=
      funext fun i => funext (referenceUV_restoreLift_apply_eq_add_image T (z i,y i))
    let e : ℂ := ∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))
    have he : (∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i))) = e := by
      simp [e, k, referenceUV_liftSign]
    have he2 : e^2 = 1 := by
      simp only [e, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ =>
        Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
    rw [hlift, hImage (fun i l => y i l + referenceUV_squareCellLift T (z i)) k, he]
    change (e * φ z) * e = φ z
    rw [mul_right_comm, ← pow_two, he2, one_mul]
  have htrans (z : Fin (n+1) → G) (t : G) : φ (fun i => z i + t) = φ z := by
    let v (i : Fin (n+1)) := referenceUV_squareCellLift T (z i) + referenceUV_squareCellLift T t
    let k (i : Fin (n+1)) := referenceUV_liftImageIndex T (v i)
      (referenceUV_squareCellLift T (z i+t))
    have hlift (i : Fin (n+1)) : referenceUV_squareCellLift T (z i+t) =
        v i + referenceUV_imageDisplacement T (k i) := by
      apply referenceUV_add_image_of_quotient_eq
      rw [referenceUV_squareCellLift_quotient]
      have hAdd (a b : ℝ × ℝ) : referenceUV_toSquareTorus T (a+b) =
          referenceUV_toSquareTorus T a + referenceUV_toSquareTorus T b :=
        Prod.ext (AddCircle.coe_add T a.1 b.1) (AddCircle.coe_add T a.2 b.2)
      dsimp only [v]
      rw [hAdd, referenceUV_squareCellLift_quotient, referenceUV_squareCellLift_quotient]
    have himage : (fun i l => y i l + referenceUV_squareCellLift T (z i+t)) =
        fun i l => (y i l + v i) + referenceUV_imageDisplacement T (k i) := by
      funext i l
      rw [hlift i]
      exact (add_assoc _ _ _).symm
    change F (fun i l => y i l + referenceUV_squareCellLift T (z i+t)) = φ z
    rw [himage, hImage (fun i l => y i l + v i) (fun i _ => k i),
      Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul]
    simpa only [v, add_assoc] using
      hTrans (fun i l => y i l + referenceUV_squareCellLift T (z i))
        (referenceUV_squareCellLift T t)
  simp_rw [hsign]
  rw [referencePlanar_squareTorus_integral_eq_area_mul_pinned T hT root φ hφ B
    (fun _ => hB _) htrans, ← integral_const_mul]

end TiltedIsing.Impl.Reference.Packet7R1
