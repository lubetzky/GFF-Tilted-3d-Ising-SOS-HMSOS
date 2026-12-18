-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The absolute source test on restored UV words -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Testing the original labelled source slots of a restored UV word uses the
Haar integral of the first source and sup bounds on the others. Coincident
source slots retain the same bound because the common translation is integrated
once for each pinned configuration. -/
theorem stagedInitialProfile_lintegral_le {f m : ℕ} (T : ℝ) [Fact (0 < T)]
    (U : VectorMeasure ((Fin f ⊕ Fin (m+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation]
    (J : Fin (m+1) → ReferenceUVSquareTorus T → ℂ) (hJ : ∀ i, Measurable (J i))
    (C : Fin m → ℝ≥0∞) (hC : ∀ i x, ‖J i.succ x‖ₑ ≤ C i) :
    let q := referenceUV_toSquareTorus T
    (∫⁻ x, ‖J 0 (q (x (.inr 0)))‖ₑ * ∏ i : Fin m, ‖J i.succ (q (x (.inr i.succ)))‖ₑ
      ∂(referenceUV_restoreCoefficient T U).variation) ≤
      (∫⁻ x, ‖J 0 x‖ₑ) * (∏ i, C i) * U.variation Set.univ := by
  classical
  intro q
  letI initialHaarInvariant : (volume : Measure (ReferenceUVSquareTorus T)).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle T)).prod volume).IsAddLeftInvariant
    infer_instance
  let W := (Fin f ⊕ Fin (m+1)) → ℝ × ℝ
  let weight (x : W) :=
    ‖J 0 (q (x (.inr 0)))‖ₑ * ∏ i : Fin m, ‖J i.succ (q (x (.inr i.succ)))‖ₑ
  have hSlot (i : Fin (m+1)) : Measurable (fun x : W => ‖J i (q (x (.inr i)))‖ₑ) :=
    ((hJ i).comp ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply _))).enorm
  have hWeight : Measurable weight := (hSlot 0).mul (Finset.measurable_prod _ fun i _ => hSlot i.succ)
  let lift := referenceUV_restoreLift (I := Fin f ⊕ Fin (m+1)) T
  have hLift : Measurable lift := referenceUV_restoreLift_measurable T
  change (∫⁻ x, weight x ∂(referenceUV_restoreCoefficient T U).variation) ≤ _
  calc
    _ ≤ ∫⁻ x, weight x ∂((volume : Measure (ReferenceUVSquareTorus T)).prod U.variation).map lift :=
      lintegral_mono' (referenceUV_restoreCoefficient_variation_le T U) le_rfl
    _ = ∫⁻ x, ∫⁻ y, weight (lift (y, x)) ∂volume ∂U.variation := by
      rw [lintegral_map hWeight hLift]
      exact lintegral_prod_symm' _ (hWeight.comp hLift)
    _ ≤ ∫⁻ _ : W, (∫⁻ z, ‖J 0 z‖ₑ) * ∏ i, C i ∂U.variation := by
      refine lintegral_mono fun x => ?_
      have hTranslate (y : ReferenceUVSquareTorus T) (i : Fin (m+1)) :
          q (lift (y,x) (.inr i)) = q (x (.inr i)) + y :=
        referenceUV_squareCellLift_quotient T _
      have hMeas : Measurable (fun y : ReferenceUVSquareTorus T => ‖J 0 (q (x (.inr 0)) + y)‖ₑ) :=
        ((hJ 0).comp (measurable_const.add measurable_id)).enorm
      calc
        _ ≤ ∫⁻ y, ‖J 0 (q (x (.inr 0)) + y)‖ₑ * ∏ i, C i := by
          refine lintegral_mono fun y => ?_
          simp only [weight, hTranslate]
          exact mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hC i _)
        _ = _ := by
          rw [lintegral_mul_const _ hMeas,
            lintegral_add_left_eq_self (μ := (volume : Measure (ReferenceUVSquareTorus T)))
              (fun z => ‖J 0 z‖ₑ) (q (x (.inr 0)))]
    _ = _ := lintegral_const _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
