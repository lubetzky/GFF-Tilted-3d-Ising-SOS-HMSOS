-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSuccessor
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

/-! # Engineering price of the prescribed quartic atom -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The selected discriminant floor pays the same signed quartic atom
at either receiving degree weight. The result gives both the finite
label price and the plane mass of the atom. -/
theorem selectedStagedPrescribedQuartic_price
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (q : ℂ)
    (κ ρ R : ℝ) (hR : 0 < R) :
    let D := packet7C3SelectedChart P i
    let a := nativePositionPrescribedQuarticContacts D q
    let labels := nativePositionLocalWordLabels
    let F := ∑ l, ENNReal.ofReal (nativeJetContactWeight 0 ρ R (labels.directions 0 l)) * ‖a 0 l‖ₑ
    nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ ρ R R (labels.directions 0)
      (fun l => VectorMeasure.dirac 0 (a 0 l)) = F ∧
    F ≤ ENNReal.ofReal (ρ^4/s.val^2 * ‖q‖) := by
  classical
  intro D a labels F
  refine ⟨nativePositionContactAtoms_plane_mass_eq labels a 0 κ ρ R,?_⟩
  let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
  have hWeight : nativeJetContactWeight 0 ρ R (labels.directions 0 lq) = ρ^4 := by
    change nativeJetContactWeight 0 ρ R (fun _ : Fin 4 => []) = _
    unfold nativeJetContactWeight
    simp only [ordinaryJetOrder,List.length_nil,Finset.sum_const_zero,add_zero,pow_zero,mul_one]
    rw [show (Real.sqrt R)^4 = R^2 by rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hR.le],
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne'),max_eq_right (by positivity)]
  let Δ := (packet7C3Parameters D).sqrtDisc
  have hΔ := packet7C3SelectedChart_sqrtDisc_ge P i
  have hΔpos : 0 < Δ := s.property.trans_le hΔ
  have hQ : a 0 lq = q / (Δ : ℂ)^2 := by
    simp only [a,lq,nativePositionPrescribedQuarticContacts,Fin.cases_zero,ite_true,Δ]
  dsimp only [F]
  rw [Finset.sum_eq_single lq]
  · rw [hWeight,hQ,← ofReal_norm,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΔpos,
      ← ENNReal.ofReal_mul (show 0 ≤ ρ^4 from by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      _ ≤ ρ^4 * (‖q‖ / s.val^2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos s.property _)
            (pow_le_pow_left₀ s.property.le hΔ _)) (by positivity)
      _ = _ := by ring
  · intro l _ hl
    have hZero : a 0 l = 0 := by
      cases l with
      | inl _ => rfl
      | inr β =>
        simp only [a,nativePositionPrescribedQuarticContacts,Fin.cases_zero,
          ite_eq_right (fun he => hl (congrArg Sum.inr he))]
    rw [hZero,enorm_zero,mul_zero]
  · simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
