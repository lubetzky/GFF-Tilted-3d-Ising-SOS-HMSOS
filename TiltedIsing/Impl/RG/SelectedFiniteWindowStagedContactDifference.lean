-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedContractedRegroup

/-! # Signed contact differences on the two grouped plane trajectories -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG.Packet3 Packet7R1

/-- Once the relevant words agree, the difference of the undivided
quartic or quadratic reads costs only the mass of the incoming difference.
The constant is independent of the receiving depth. -/
theorem selectedStagedPlaneContact_difference_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := stagedScale j
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 →
      ∀ (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ U V : SelectedPlaneWords,
        let word (Y : SelectedPlaneWords) (p : SelectedScalarInputWord) := Y p.1.val 0 p.2 Fin.elim0
        (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word U p).variation) < ⊤) →
        (∀ p, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p).variation) < ⊤) →
        (∀ p : SelectedScalarInputWord,
          ¬ 3 ≤ p.1.val/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2) → word U p = word V p) →
        let mass (p : SelectedScalarInputWord) := nativePositionPlaneLabelMass κ ρ R
          (selectedPlaneDirections ∘ p.2)
        let E := ∑' p, max (mass p (word U p)) (mass p (word V p))
        let Δ := ∑' p, mass p (word U p - word V p)
        ENNReal.ofReal θ * E ≤ 1/2 → Δ < ⊤ →
        ∀ lab : NativePositionLocalLabel 0,
          lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
          let cut (Y : SelectedPlaneWords) := finiteWindowGroupedPlaneOrdinaryContact D z 1 j Y lab
          Summable (cut U) → Summable (cut V) →
          ‖(∑' p, cut U p) - (∑' p, cut V p)‖ ≤
            ((24 * (((ρ/2)^4)⁻¹) + 72 * (((ρ/2)^2)⁻¹)) *
              (80*Γ/ρ^2 + 280)) * Δ.toReal := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,H⟩ := finiteWindowGroupedContractedContact_differenceMassAtRatio_le P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro i g j z D R hNative hz κ ρ hκ hκ₀ hρΓ U V word hU hV hSame mass E Δ hSmall hΔ
    lab hLab cut hSumU hSumV
  have hρ : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 16)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρΓ
  have hFinite (p : SelectedScalarInputWord) : IsFiniteMeasure (word U p).variation := by
    let : Nonempty (Slots p.1.val 0) := ⟨.inl ⟨0,p.1.property.2⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt (hU p)
  have hEstimate := (finiteWindowGroupedPlaneContact_tsum_sub_le_of_commonRelevant D z j U V
    lab hFinite hSame hSumU hSumV).trans
      (H i g j z hNative hz κ ρ hκ hκ₀ hρΓ U V hU hV lab hLab hSmall)
  let C : ℝ≥0∞ := 24 * ENNReal.ofReal (((ρ/2)^4)⁻¹) + 72 * ENNReal.ofReal (((ρ/2)^2)⁻¹)
  have hBound :
      ‖(∑' p, cut U p) - (∑' p, cut V p)‖ₑ ≤
        C * (5 * ENNReal.ofReal (16*Γ/ρ^2) + 280) * Δ := by
    apply hEstimate.trans
    apply mul_le_mul' _ le_rfl
    apply mul_le_mul' le_rfl
    apply add_le_add_right
    rw [mul_assoc]
    refine (mul_le_mul' (le_refl (560 : ℝ≥0∞)) hSmall).trans_eq ?_
    have h : ENNReal.ofReal ((560 : ℝ) * (2 : ℝ)⁻¹) = ENNReal.ofReal 280 := by norm_num
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (560 : ℝ)),
      ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))] at h
    simpa only [ENNReal.ofReal_ofNat, one_div] using h
  have hTop : C * (5 * ENNReal.ofReal (16*Γ/ρ^2) + 280) * Δ ≠ ⊤ := by
    dsimp only [C]
    finiteness
  have hReal := ENNReal.toReal_mono hTop hBound
  dsimp only [C] at hReal
  simp only [ENNReal.toReal_mul] at hReal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at hReal
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal,
    show 0 ≤ 16*Γ/ρ^2 by positivity, show 0 ≤ Γ/ρ^2 by positivity,
    show 0 ≤ ((ρ/2)^4)⁻¹ by positivity, show 0 ≤ ((ρ/2)^2)⁻¹ by positivity,
    mul_div_assoc, ← mul_assoc] at hReal ⊢
  exact hReal

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
