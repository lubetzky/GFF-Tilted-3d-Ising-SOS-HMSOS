-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneContactMass
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticRate
import TiltedIsing.Impl.Reference.QuarticRestartEstimates
import TiltedIsing.Impl.Reference.GMT17PrintedComparison
public import TiltedIsing.Impl.Reference.Geometric

/-! # Adjacent-depth variation of the prescribed plane quartic -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The prescribed ordinary blocks at two depths have one common local
label. In common receiving units the signed difference has exactly the
mass of the quartic increment divided by the chart discriminant. -/
theorem nativePositionPrescribedOrdinaryContacts_planeDifferenceMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j k : ℕ)
    (κ ρ R : ℝ) (hR : 0 < R) :
    let labels := nativePositionLocalWordLabels
    let A := nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w k)
    let B := nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w j)
    nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
      (A 0 - B 0) = ENNReal.ofReal (ρ^4) *
        ‖(packet7C3ComplexQuartic D k g - packet7C3ComplexQuartic D j g) /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ := by
  classical
  intro labels A B
  let l₀ : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
  let c := (packet7C3ComplexQuartic D k g - packet7C3ComplexQuartic D j g) /
    ((packet7C3Parameters D).sqrtDisc : ℂ)^2
  have hContact (l : NativePositionLocalLabel 0) :
      (A 0 - B 0) l = VectorMeasure.dirac 0 (if l = l₀ then c else 0) := by
    have hAmplitude (n : ℕ) :
        nativePositionPrescribedContacts D g w n 0 l =
          if l = l₀ then packet7C3ComplexQuartic D n g /
            ((packet7C3Parameters D).sqrtDisc : ℂ)^2 else 0 := by
      change nativePositionPrescribedOrdinaryContacts D g n l = _
      change ((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕
        (Fin 4 → Bool × Bool) at l
      cases l with
      | inl β => simp [nativePositionPrescribedOrdinaryContacts, l₀]
      | inr β =>
        split_ifs with h
        · have hβ : β = nativePositionLocalQuarticColors := Sum.inr.inj h
          subst β
          unfold nativePositionPrescribedOrdinaryContacts
          dsimp only
          split_ifs with h'
          · rfl
          · exact (h' rfl).elim
        · unfold nativePositionPrescribedOrdinaryContacts
          dsimp only
          split_ifs with hβ
          · exact (h (congrArg Sum.inr hβ)).elim
          · rfl
    ext S hS
    simp only [Pi.sub_apply, A, B, nativePositionContactAtoms, sub_apply,
      hAmplitude]
    by_cases hx : 0 ∈ S
    · simp only [VectorMeasure.dirac_apply_of_mem hS hx]
      split_ifs <;> simp [c, sub_div]
    · simp [VectorMeasure.dirac_apply_of_notMem hx]
  unfold nativeJetPlaneFamilyMass
  rw [tsum_eq_single l₀]
  · rw [hContact, ite_eq_left rfl]
    have hMeas : Measurable (fun x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ =>
        referencePlanar_steinerWeight κ (R • x)) :=
      (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
    change ENNReal.ofReal (ρ^4 * (Real.sqrt R)^4 * R^(ordinaryJetOrder
      (fun _ : Fin 4 => []) + 0) / R^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(VectorMeasure.dirac (0 : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) c).variation) = _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hMeas, smul_eq_mul]
    have hWeight : referencePlanar_steinerWeight κ (0 : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
        (fun _ : Fin 4 ⊕ Fin 0 => (0 : ℝ × ℝ)))) = 1
      rw [Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    rw [smul_zero, hWeight, mul_one]
    congr 1
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
    rw [show (Real.sqrt R)^4 = R^2 by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hR.le]]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
  · intro l hl
    simp [hContact, hl]

/-- On the selected member, the aligned quartic contact changes at the
half-rate on the disc supplied by the GMT17 input. The bound accepts any common
receiving radius and Steiner exponent. -/
theorem selectedNativeOrdinaryContacts_planeShift_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧
      ∀ i w j (g : ℂ), ‖g‖ < d → ∀ κ ρ R : ℝ, 0 < R →
        let D := packet7C3SelectedChart P i
        let labels := nativePositionLocalWordLabels
        let rows n := nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w n)
        nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
          (rows (j+1) 0 - rows j 0) ≤
            ENNReal.ofReal (ρ^4 * C * ‖g‖ * decay (1/2)^j) := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sr, hSr, hRestart⟩ :=
    selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  obtain ⟨S, hS, _, hRate⟩ :=
    packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
      support hsupport S₀ hS₀ ⟨Sr, hSr, fun _ _ _ P hs => hRestart P hs⟩ hV2 hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, C, hd, hC, hInc⟩ := hRate W s b P hs
  refine ⟨d, C / s.val^2, hd, div_nonneg hC (sq_nonneg _), ?_⟩
  intro i w j g hg κ ρ R hR D labels rows
  rw [nativePositionPrescribedOrdinaryContacts_planeDifferenceMass D g w j (j+1) κ ρ R hR]
  have hDisc : s.val ≤ (packet7C3Parameters D).sqrtDisc := packet7C3SelectedChart_sqrtDisc_ge P i
  have hSquare := pow_le_pow_left₀ s.property.le hDisc 2
  have hPositive : 0 < s.val^2 := pow_pos s.property _
  have hNorm : ‖((packet7C3Parameters D).sqrtDisc : ℂ)‖ = (packet7C3Parameters D).sqrtDisc :=
    Complex.norm_of_nonneg (s.property.le.trans hDisc)
  have hBound : ‖(packet7C3ComplexQuartic D (j+1) g - packet7C3ComplexQuartic D j g) /
      ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤
        (C / s.val^2) * ‖g‖ * decay (1/2)^j := by
    rw [norm_div, norm_pow, hNorm]
    calc
      _ ≤ ‖packet7C3ComplexQuartic D (j+1) g - packet7C3ComplexQuartic D j g‖ / s.val^2 :=
        div_le_div_of_nonneg_left (norm_nonneg _) hPositive hSquare
      _ ≤ (C * ‖g‖ * decay (1/2)^j) / s.val^2 :=
        div_le_div_of_nonneg_right (hInc i j g hg) hPositive.le
      _ = _ := by ring
  rw [show ρ^4 * (C / s.val^2) * ‖g‖ * decay (1/2)^j =
    ρ^4 * ((C / s.val^2) * ‖g‖ * decay (1/2)^j) by ring,
    ENNReal.ofReal_mul (show 0 ≤ ρ^4 by positivity)]
  exact mul_le_mul' le_rfl (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hBound)

end TiltedIsing.Impl.Reference.Packet7R1
