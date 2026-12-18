-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePreparedActivity
public import TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact
import all TiltedIsing.Impl.RG.SelectedOrdinaryKineticContact

/-! # The quadratic kinetic correction in the Route B plane activity -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The ordinary kinetic subtraction is supported on the four
one-derivative rows and costs only the quadratic field price. -/
theorem packet9RouteBReferenceKinetic_activity_le_of_ratio
    (D : AdaptedInfraredCutoffData) (g κ A : ℝ) (M j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2) :
    (∑' z : (Fin 2 → SelectedPlaneLeg) × (Fin 0 → Fin 3),
      boundedSourceInputActivity M κ A 1 j (selectedP180KineticSubtraction D g j)
        ⟨2,0,z⟩) ≤ ENNReal.ofReal (8 * A^2 * ‖nativeStepRatio D g j‖) := by
  classical
  let e (p : Bool × Fin 2) :=
    (kineticLegs p.1 p.2, (Fin.elim0 : Fin 0 → Fin 3))
  let E := Finset.univ.image e
  let F (z : (Fin 2 → SelectedPlaneLeg) × (Fin 0 → Fin 3)) :=
    boundedSourceInputActivity M κ A 1 j (selectedP180KineticSubtraction D g j) ⟨2,0,z⟩
  let ratio := nativeStepRatio D g j
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by unfold R; positivity
  have hw : referencePlanar_steinerWeight κ (0 : Pos 2 0) = 1 := by
    unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
    change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
      (fun _ : Fin 2 ⊕ Fin 0 => (0 : ℝ × ℝ)))) = 1
    rw [Finset.image_const Finset.univ_nonempty]
    simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
  have hmeas : Measurable (fun x : Pos 2 0 => referencePlanar_steinerWeight κ (R • x)) :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul _)
  let K (β : Fin 2 → SelectedPlaneLeg) :=
    ∑ a : Fin 2, if (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 ∧
        selectedPlaneDirections (β 0) = [] ∧ selectedPlaneDirections (β 1) = [a]
      then nativePositionKineticContacts D g j 0 (nativePositionKineticLabel (β 0).1.1 a)
      else 0
  have hNeg (β : Fin 2 → SelectedPlaneLeg) (c : Fin 0 → Fin 3) :
      selectedP180KineticSubtraction D g j 2 0 β c = -VectorMeasure.dirac 0 (K β) := by
    simp [selectedP180KineticSubtraction, prepared, K]
  have hSupp z (hz : z ∉ E) : F z = 0 := by
    have hK : K z.1 = 0 := by
      refine Finset.sum_eq_zero fun a _ => ite_eq_right fun h => ?_
      have he := kineticLegs_eq_of_labels z.1 a h.1 h.2.1 h.2.2
      exact hz (Finset.mem_image.mpr ⟨((z.1 0).1.1,a), Finset.mem_univ _,
        Prod.ext he.symm (Subsingleton.elim _ _)⟩)
    simp [F, boundedSourceInputActivity, hNeg, hK]
  have hKinetic (χ : Bool) (a : Fin 2) :
      ‖nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a)‖ ≤ 2 * ‖ratio‖ := by
    have hInv : ‖(1 + ratio)⁻¹‖ ≤ 2 := by
      have h := norm_sub_le (1 + ratio) ratio
      rw [add_sub_cancel_right, norm_one] at h
      rw [norm_inv]
      exact inv_le_of_inv_le₀ (by norm_num) (by dsimp [ratio] at h; linarith)
    have hEq : ‖nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a)‖ =
        ‖(1 + ratio)⁻¹‖ * ‖ratio‖ := by
      fin_cases a <;> cases χ <;>
        simp [nativePositionKineticContacts, nativePositionKineticLabel,
          nativePositionLocalPairColors, nativeDivisor_eq_one_add_stepRatio, ratio]
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
  have hAt (p : Bool × Fin 2) : F (e p) ≤ ENNReal.ofReal (2 * A^2 * ‖ratio‖) := by
    obtain ⟨χ,a⟩ := p
    let β := kineticLegs χ a
    have h₀ : selectedPlaneDirections (β 0) = [] := (kineticLegs_directions χ a).1
    have h₁ : selectedPlaneDirections (β 1) = [a] := (kineticLegs_directions χ a).2
    have hcol : (fun k => (β k).1) = nativePositionLocalPairColors (β 0).1.1 := by
      simp [β, kineticLegs, nativePositionLocalPairColors]
    have hK : K β = nativePositionKineticContacts D g j 0 (nativePositionKineticLabel χ a) := by
      unfold K
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left ⟨hcol,h₀,h₁⟩]
        simp [β, kineticLegs, nativePositionLocalPairColors]
      · intro b _ hab
        simp [show selectedPlaneDirections (β 1) = [a] from h₁, Ne.symm hab]
      · simp
    have hk : (∑ i, (selectedPlaneDirections (β i)).length) = 1 := by
      simp [Fin.sum_univ_two, h₀, h₁]
    simp only [F, e, boundedSourceInputActivity, Prod.mk.injEq, even_two,
      Nat.ofNat_pos, zero_le, and_self, ite_true, hNeg, one_pow, mul_one, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, VectorMeasure.variation_neg]
    change ENNReal.ofReal ((A * Real.sqrt R)^2 * R^((∑ i,
      (selectedPlaneDirections (β i)).length) + 0) / R^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(VectorMeasure.dirac (0 : Pos 2 0) (K β)).variation) ≤ _
    rw [hk, add_zero, pow_one, mul_pow, Real.sq_sqrt hR.le, mul_assoc, ← pow_two,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hR.ne'), VectorMeasure.variation_dirac,
      lintegral_smul_measure, lintegral_dirac' _ hmeas, smul_zero, hw, smul_eq_mul, mul_one, hK,
      ← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg A)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ A^2 * (2 * ‖ratio‖) := mul_le_mul_of_nonneg_left (hKinetic χ a) (sq_nonneg A)
      _ = _ := by ring
  change (∑' z, F z) ≤ _
  rw [tsum_eq_sum hSupp]
  refine (Finset.sum_le_sum (g := fun _ => ENNReal.ofReal (2 * A^2 * ‖ratio‖))
    fun z hz => ?_).trans ?_
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
    exact hAt p
  · have hCard : E.card ≤ 4 := Finset.card_image_le.trans (by simp)
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hCast : (E.card : ℝ≥0∞) ≤ 4 := Nat.cast_le.mpr hCard
    refine (mul_le_mul' hCast le_rfl).trans_eq ?_
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [ratio]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
end
