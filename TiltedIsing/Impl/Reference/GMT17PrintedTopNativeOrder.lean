-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
public import TiltedIsing.Impl.Reference.GMT17NativePlaneReadoutChecks
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # Changing the order of native retained fields -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem planeDatumLeg_permute_retained {s d : ℕ} (D : PlaneWickDatum s d)
    (w : Fin (2 * (d + 1)) → Leg) (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    planeDatumLeg (planeWickDatumPermuteOutput D σ) (w ∘ σ) = planeDatumLeg D w := by
  classical
  let E := planeWickDatumPermuteOutput D σ
  funext b
  by_cases h : b ∈ Set.range D.external
  · obtain ⟨i, rfl⟩ := h
    have he : E.external (σ.symm i) = D.external i := by
      simp [E, planeWickDatumPermuteOutput]
    conv_lhs => rw [← he]
    rw [planeDatumLeg_external, planeDatumLeg_external, Function.comp_apply, Equiv.apply_symm_apply]
  · have hE : b ∉ Set.range E.external := by
      rintro ⟨i, rfl⟩
      exact h ⟨σ i, rfl⟩
    change planeDatumLeg E (w ∘ σ) (⟨b, hE⟩ : {b // b ∉ Set.range E.external}).val =
      planeDatumLeg D w (⟨b, h⟩ : {b // b ∉ Set.range D.external}).val
    rw [planeDatumLeg_internal E, planeDatumLeg_internal D]

private theorem planeConnectedPfaffian_permute_retained {s d : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum s d) (w : Fin (2 * (d + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    planeConnectedPfaffian C (planeWickDatumPermuteOutput D σ) (w ∘ σ) =
      planeConnectedPfaffian C D w := by
  simp only [planeConnectedPfaffian, planeInternalSlots_permute_output, planeDatumLeg_permute_retained]

/-- Reordering the external slots multiplies the native Wick
coefficient in (6.52), p. 54, by exactly the exterior signature.
The restored complete input word and its fast Pfaffian are the same. -/
theorem planeWickTerm_permute_retained {s d : ℕ} (C : Leg → Leg → ℂ) (K : PlaneKernel)
    (D : PlaneWickDatum s d) (w : Fin (2 * (d + 1)) → Leg)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    planeWickTerm C K (w ∘ σ) (planeWickDatumPermuteOutput D σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeWickTerm C K w D := by
  have hphase :
      (∏ i, (fermiPhase ((w ∘ σ) i).2 ((w ∘ σ) i).1)⁻¹) =
        ∏ i, (fermiPhase (w i).2 (w i).1)⁻¹ :=
    Equiv.prod_comp σ (fun i => (fermiPhase (w i).2 (w i).1)⁻¹)
  simp only [planeWickTerm, planeInternalSlots_permute_output,
    planeDatumLeg_permute_retained, planeConnectedPfaffian_permute_retained, hphase]
  rw [planeExternalSign_permute_output]
  split_ifs
  · simp
  · ring

private theorem planeWickDatumPermuteOutput_mul {s d : ℕ} (D : PlaneWickDatum s d)
    (σ τ : Equiv.Perm (Fin (2 * (d + 1)))) :
    planeWickDatumPermuteOutput (planeWickDatumPermuteOutput D σ) τ =
      planeWickDatumPermuteOutput D (σ * τ) := by
  rfl

private theorem planeWickDatumPermuteOutput_one {s d : ℕ} (D : PlaneWickDatum s d) :
    planeWickDatumPermuteOutput D 1 = D := by
  cases D
  rfl

private noncomputable def retainedPermutationEquiv {s d : ℕ}
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) : Equiv.Perm (PlaneWickDatum s d) where
  toFun D := planeWickDatumPermuteOutput D σ
  invFun D := planeWickDatumPermuteOutput D σ⁻¹
  left_inv D := by
    simp only [planeWickDatumPermuteOutput_mul, mul_inv_cancel, planeWickDatumPermuteOutput_one]
  right_inv D := by
    simp only [planeWickDatumPermuteOutput_mul, inv_mul_cancel, planeWickDatumPermuteOutput_one]

/-- The native fast top coefficient is alternating in the retained
word, by signed reindexing of the (6.52), p. 54, contractions. -/
theorem planeFastContribution_top_alternating (a : ℝ) :
    PlaneAlternating (planeFastContribution 0 (planeBare a)) := by
  intro d w σ
  unfold planeFastContribution
  rw [← tsum_mul_left]
  apply tsum_congr
  intro s
  unfold planeRawConnectedOrder
  let E : Equiv.Perm (PlaneWickDatum (s + 1) d) := retainedPermutationEquiv σ
  have he := E.tsum_eq (fun D =>
    planeWickTerm (planeCovariance 0 (planeRatio (planeBare a))) (planePrepared (planeBare a))
      (w ∘ σ) D)
  rw [← he]
  have h (D : PlaneWickDatum (s + 1) d) :
      planeWickTerm (planeCovariance 0 (planeRatio (planeBare a))) (planePrepared (planeBare a))
          (w ∘ σ) (E D) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          planeWickTerm (planeCovariance 0 (planeRatio (planeBare a))) (planePrepared (planeBare a)) w D :=
    planeWickTerm_permute_retained _ _ D w σ
  simp_rw [h, tsum_mul_left, mul_left_comm]

end TiltedIsing.Impl.Reference.GMT17Printed
