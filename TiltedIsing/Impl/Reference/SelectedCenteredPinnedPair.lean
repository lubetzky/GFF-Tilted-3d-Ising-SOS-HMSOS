-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairImages
import TiltedIsing.Impl.RG.ReferencePlanarHistoryHaarPin
import TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # Signed removal of the common translation of a centered history -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem even_image_product {f : ℕ} (hf : Even f) (n : ℤ × ℤ) :
    (∏ _ : Fin f, referenceDensityTorusImageSign n) = 1 := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨k, rfl⟩ := hf
  rw [← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]

/-- For a signed history with even incoming blocks, multiplying the
restored readout by the free Haar area exactly cancels the common
translation. All the incoming coefficient measures are paired in the
original signed charts. The two transformation laws are used before
integrating the resulting pinned test. -/
theorem centeredHistory_pair_eq_pinned
    {n : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (T : ℝ) [Fact (0 < T)] (hT : 0 < T) (root : Fin (n+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ y (k : ∀ i, Fin (f i) → ℤ × ℤ),
      F (fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (k i l)
        | .inr l => Fin.elim0 l) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (k i l)) * F y)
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
    let k (i : Fin (n+1)) (l : Fin (f i)) :=
      referenceUV_restoreLiftImages T (z i, y i) (.inl l)
    have hlift : (fun i => referenceUV_restoreLift T (z i,y i)) =
        fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_squareCellLift T (z i) +
            referenceUV_imageDisplacement T (k i l)
        | .inr l => Fin.elim0 l := by
      funext i l
      cases l with
      | inl l => exact referenceUV_restoreLift_apply_eq_add_image T (z i,y i) (.inl l)
      | inr l => exact Fin.elim0 l
    let e : ℂ := ∏ i, ∏ l, referenceDensityTorusImageSign (k i l)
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
        fun i l => match l with
        | .inl l => (y i (.inl l) + v i) + referenceUV_imageDisplacement T (k i)
        | .inr l => Fin.elim0 l := by
      funext i l
      cases l with
      | inl l => simp only [hlift, add_assoc]
      | inr l => exact Fin.elim0 l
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
