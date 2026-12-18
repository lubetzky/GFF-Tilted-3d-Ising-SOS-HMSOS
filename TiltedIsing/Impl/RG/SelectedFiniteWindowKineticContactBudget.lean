-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticContacts

/-! # Depth-independent price of the restored kinetic subtraction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

private theorem kineticContact_weightedAmplitude_le
    (m : Fin 2) (ρ R : ℝ) (hR : 0 < R) (z : ℂ) (l : NativePositionLocalLabel m) :
    ENNReal.ofReal (nativeJetContactWeight m.val ρ R (nativePositionLocalWordLabels.directions m l)) *
      ‖finiteWindowKineticContacts z m l‖ₑ ≤
    ENNReal.ofReal (ρ^2) * (‖(1 + z)⁻¹‖ₑ * ‖z‖ₑ) := by
  refine Fin.cases (motive := fun m => ∀ l : NativePositionLocalLabel m,
    ENNReal.ofReal (nativeJetContactWeight m.val ρ R (nativePositionLocalWordLabels.directions m l)) *
      ‖finiteWindowKineticContacts z m l‖ₑ ≤ ENNReal.ofReal (ρ^2) * (‖(1 + z)⁻¹‖ₑ * ‖z‖ₑ))
      ?_ ?_ m l
  · rintro (⟨β, _ | ⟨field, axis⟩⟩ | β)
    · simp [finiteWindowKineticContacts]
    · let d := nativePositionQuadraticContactDirs (some (field,axis))
      have hd : ordinaryJetOrder d = 1 := by
        fin_cases field <;>
          simp [d, ordinaryJetOrder, Fin.sum_univ_two, nativePositionQuadraticContactDirs]
      have hW : nativeJetContactWeight (f := 2) 0 ρ R d = ρ^2 := by
        rw [nativeJetContactWeight, hd, add_zero, pow_one, Real.sq_sqrt hR.le]
        rw [show ρ^2 * R * R / R^2 = ρ^2 from by field_simp]
        exact max_eq_right (sq_nonneg ρ)
      change ENNReal.ofReal (nativeJetContactWeight (f := 2) 0 ρ R d) *
        ‖if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then
          (1 + z)⁻¹ * z * (if axis = 0 then 1 else Complex.I * (if (β 0).1 then 1 else -1))
          else 0‖ₑ ≤ _
      rw [hW]
      have hI : ‖Complex.I‖ₑ = 1 := by
        rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one]
      split_ifs
      all_goals simp [enorm_mul, hI]
    · simp [finiteWindowKineticContacts]
  · intro l
    simp [finiteWindowKineticContacts]

/-- The slope carried by the kinetic atom cancels its full engineering
scale weight. The contact budget is uniform in the torus and depth
and retains the actual incoming factor of the ratio. -/
theorem finiteWindowKineticContacts_weightedMass_le
    (m : Fin 2) (T κ ρ R : ℝ) (hR : 0 < R) [Fact (0 < R*T)] (z : ℂ) :
    let labels := nativePositionLocalWordLabels
    nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m)
      (nativePositionContactAtoms labels (finiteWindowKineticContacts z) m) ≤
      Fintype.card (NativePositionLocalLabel m) * ENNReal.ofReal (ρ^2) *
        (‖(1 + z)⁻¹‖ₑ * ‖z‖ₑ) := by
  intro labels
  have hZero : nativePositionContactAtoms labels (fun _ _ => 0) m = 0 := by
    funext l
    ext E hE
    simp [nativePositionContactAtoms, hE]
  have h := nativePositionContactAtoms_torus_differenceMass_eq labels m T κ ρ R
    (finiteWindowKineticContacts z) (fun _ _ => 0)
  rw [hZero, sub_zero] at h
  rw [h,tsum_fintype]
  simp only [sub_zero]
  exact (Finset.sum_le_sum fun l _ => kineticContact_weightedAmplitude_le m ρ R hR z l).trans_eq
    (by simp [nsmul_eq_mul, mul_assoc])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
