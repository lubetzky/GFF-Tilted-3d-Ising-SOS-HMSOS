-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondBareProjectionMass
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeActivity
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSignedWords
import Mathlib.Tactic

/-! # The ordered bare carry and its signed native permutation average -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Phase-stripped ordered bare colour coefficient for one contour shape.
The first ordered field determines the translation of that contour. -/
noncomputable def secondOrderedBareShape {n : ℕ}
    (p : Fin (n + 1) → Position) (u : Fin (n + 1) → Leg) : ℂ := by
  classical
  exact if ∀ i, (u 0).1 - p 0 + p i = (u i).1 then ∏ i, fermiPrefactor (u i).2 else 0

private theorem secondOrderedBareShape_perm_condition {n : ℕ}
    (p : Fin (n + 1) → Position) (u : Fin (n + 1) → Leg) (σ : Equiv.Perm (Fin (n + 1))) :
    (∀ i, (u 0).1 - p (σ 0) + p (σ i) = (u i).1) ↔
      (∀ i, (u (σ.symm 0)).1 - p 0 + p i = (u (σ.symm i)).1) := by
  constructor
  · intro h i
    have h₀ := h (σ.symm 0)
    have hi := h (σ.symm i)
    rw [σ.apply_symm_apply] at h₀ hi
    calc
      _ = ((u 0).1 - p (σ 0) + p 0) - p 0 + p i :=
        congrArg (fun x => x - p 0 + p i) h₀.symm
      _ = (u (σ.symm i)).1 := by rw [add_sub_cancel_right, hi]
  · intro h i
    have h₀ := h (σ 0)
    have hi := h (σ i)
    rw [σ.symm_apply_apply] at h₀ hi
    calc
      _ = ((u (σ.symm 0)).1 - p 0 + p (σ 0)) - p (σ 0) + p (σ i) :=
        congrArg (fun x => x - p (σ 0) + p (σ i)) h₀.symm
      _ = (u i).1 := by rw [add_sub_cancel_right, hi]

private theorem secondOrderedBareShape_det {n : ℕ}
    (p : Fin (n + 1) → Position) (hp : Function.Injective p) (u : Fin (n + 1) → Leg) :
    (∑ i, planeBareWordKernel (fun j => (u 0).1 - p i + p j) u) =
      ((n + 1).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondOrderedBareShape p (u ∘ σ) := by
  classical
  let A := ∏ i, fermiPhase (u i).2 (u i).1
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  apply mul_right_cancel₀ hA
  rw [planeTopBareWord_anchored_signed p hp u 0, mul_assoc, Finset.sum_mul]
  apply congrArg (((n + 1).factorial : ℂ)⁻¹ * ·)
  let E : Equiv.Perm (Fin (n + 1)) ≃ Equiv.Perm (Fin (n + 1)) :=
    ⟨Equiv.symm, Equiv.symm, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv E _ _ fun σ => ?_
  have hpref :
      (∏ i, constantSiteVector (u i).1 (u i).2) =
        (∏ i, fermiPrefactor (u (σ.symm i)).2) * A := by
    simp only [constantSiteVector, Finset.prod_mul_distrib, A]
    rw [Equiv.prod_comp σ.symm (fun i => fermiPrefactor (u i).2)]
  change (if ∀ i, (u 0).1 - p (σ 0) + p (σ i) = (u i).1 then _ else 0) =
    (((Equiv.Perm.sign σ.symm : ℤ) : ℂ) * secondOrderedBareShape p (u ∘ σ.symm)) * A
  rw [Equiv.Perm.sign_symm]
  by_cases h : ∀ i, (u 0).1 - p (σ 0) + p (σ i) = (u i).1
  · have h' := (secondOrderedBareShape_perm_condition p u σ).mp h
    simp only [h, hpref, secondOrderedBareShape, Function.comp_apply, h', forall_const,
      ite_true, mul_assoc]
  · have h' := mt (secondOrderedBareShape_perm_condition p u σ).mpr h
    simp only [h, ite_false, secondOrderedBareShape, Function.comp_apply, h', mul_zero, zero_mul]

/-- The bare contour in its printed order with its endpoint activity
and the colour prefactors. Its projection is recovered by the signed
permutation average, including the inverse vertex factorial. -/
noncomputable def secondOrderedBareKernel (a : ℝ) : PlaneKernel :=
  fun d u => ∑ b : Bool, planeTopBareShapeActivity (bareCoordinate a) d b *
    secondOrderedBareShape (n := 2 * d + 1) (planeTopBareShapeOffset d b) u

/-- The signed average of the ordered bare carry equals the actual
plane interaction at every incoming degree. This is the determinant
permutation from GMT17 (6.5)–(6.6), pp. 46–47. -/
theorem secondOrderedBareKernel_signed_average (a : ℝ) (d : ℕ)
    (u : Fin (2 * (d + 1)) → Leg) :
    planeBare a d u =
      ((2 * (d + 1)).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (d + 1))),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * secondOrderedBareKernel a d (u ∘ σ) := by
  classical
  by_cases hd : d = 0
  · subst d
    simp [planeBare, secondOrderedBareKernel, planeTopBareShapeActivity]
  have hd' : 0 < d := Nat.pos_of_ne_zero hd
  have hv : bareCoordinate a < 32 := by unfold bareCoordinate; linarith [Real.exp_pos a]
  have ha : plaquetteParameter (bareCoordinate a) = a := by
    rw [plaquetteParameter, show 1 - bareCoordinate a / 32 = Real.exp a by
      unfold bareCoordinate; ring, Real.log_exp]
  let A := ∏ i, fermiPhase (u i).2 (u i).1
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
  have h := planeBare_restored_eq_shapeSum hv d u
  rw [ha] at h
  have hb (b : Bool) :
      planeTopRestoredBareContour (planeTopBareShapeOffset d b) 0 u =
        (((2 * (d + 1)).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (2 * (d + 1))),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            secondOrderedBareShape (n := 2 * d + 1) (planeTopBareShapeOffset d b) (u ∘ σ)) * A := by
    unfold planeTopRestoredBareContour
    exact congrArg (· * A) (secondOrderedBareShape_det (n := 2 * d + 1)
      (planeTopBareShapeOffset d b) (planeTopBareShapeOffset_injective_of_positive hd' b) u)
  apply mul_right_cancel₀ hA
  rw [h]
  simp only [hb, secondOrderedBareKernel, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  exact Finset.sum_congr rfl fun b _ => by ring

end TiltedIsing.Impl.Reference.GMT17Printed
