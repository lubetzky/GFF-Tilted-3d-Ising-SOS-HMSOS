-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedHaar

/-! # Cancellation of image signs in a mixed cumulant -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The product of the ordinary Haar lifts pairs at the original root positions.
The lift signs cancel against the separate image law for each field slot. -/
theorem stagedMixedVertexMeasure_pair_eq_pinned (w : Window) {r : ℕ}
    (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w)
    (F : (∀ i, Pos ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) i).f 0) → ℂ)
    (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (hImage : ∀ (y) (k : ∀ i, Fin ((Fin.cons t₀ τ : Fin (r + 1) → StagedTerm w) i).f ⊕ Fin 0 → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement (stagedTorus w) (k i l)) =
        (∏ i, referenceUV_liftSign (k i)) * F y) :
    let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ τ
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let shift (z : Fin r → ReferenceUVSquareTorus T) : Fin (r + 1) → ℝ × ℝ :=
      Fin.cons 0 (fun i => referenceUV_squareCellLift T (z i))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ τ)]) =
      ∫ᵛ x, (∫ z, F (fun i l => x i l + shift z i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (fun i => (tt i).kernel)] := by
  classical
  intro tt T shift
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let e := (MeasurableEquiv.piFinSuccAbove (fun i => Pos (tt i).f 0) 0).symm
  rw [stagedMixedVertexMeasure_pair_eq_haar w t₀ τ F hF B hB]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with z
  let k : ∀ i, Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ :=
    Fin.cons (fun _ => 0) (fun i => referenceUV_restoreLiftImages T (z i, x i.succ))
  let y (i : Fin (r + 1)) (l : Fin (tt i).f ⊕ Fin 0) := x i l + shift z i
  have he : e (x 0, fun i => referenceUV_restoreLift T (z i, x i.succ)) =
      fun i l => y i l + referenceUV_imageDisplacement T (k i l) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · funext l
      have hx : e (x 0, fun i => referenceUV_restoreLift T (z i, x i.succ)) 0 = x 0 := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
        exact @Fin.insertNth_apply_same r (fun i => Pos (tt i).f 0) 0 _ _
      rw [hx]
      simp [y, shift, k, referenceUV_imageDisplacement]
    · funext l
      have hx : e (x 0, fun i => referenceUV_restoreLift T (z i, x i.succ)) j.succ =
          referenceUV_restoreLift T (z j, x j.succ) := by
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
        exact @Fin.insertNth_apply_succAbove r (fun i => Pos (tt i).f 0) 0 _ _ j
      rw [hx]
      change referenceUV_restoreLift T (z j, x j.succ) l =
        x j.succ l + referenceUV_squareCellLift T (z j) +
          referenceUV_imageDisplacement T (referenceUV_restoreLiftImages T (z j, x j.succ) l)
      exact referenceUV_restoreLift_apply_eq_add_image T (z j, x j.succ) l
  have hSign : ∏ i, referenceUV_liftSign (k i) =
      ∏ i, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i, x i.succ)) := by
    rw [Fin.prod_univ_succ]
    have h0 : referenceUV_liftSign (k 0) = 1 := by
      simp [k, referenceUV_liftSign, referenceDensityTorusImageSign]
    rw [h0, one_mul]
    rfl
  have hSq : (∏ i, referenceUV_liftSign (k i)) ^ 2 = 1 := by
    simp only [referenceUV_liftSign, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
  change F (e (x 0, _)) * _ = F y
  rw [he, hImage y k, ← hSign, mul_comm _ (F y), mul_assoc, ← pow_two, hSq, mul_one]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
