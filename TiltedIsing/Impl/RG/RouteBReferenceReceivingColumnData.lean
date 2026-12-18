-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingWeightedSymbol
import TiltedIsing.Impl.RG.RouteBReferenceReceivingNativeMass
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.PlaneTrimMassFromSource
import TiltedIsing.Impl.Reference.W4MarkedPlaneSize

/-! # The untrimmed receiving mass at the track's incoming degree price -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem receivingPlaneMass_mono_price {I : Fin 2 → Type*}
    (L : NativePositionWordLabels I) (U : NativePositionWords L)
    (m : Fin 2) {κ a ρ R : ℝ} (ha : 0 ≤ a) (hρ : a ≤ ρ) (hR : 0 < R) :
    nativeJetPlaneFamilyMass (L.degree m) κ a R R (L.directions m) (U m) ≤
      nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m) (U m) := by
  have h : a * Real.sqrt ‖(1 : ℂ)‖ ≤ ρ := by simpa only [norm_one, Real.sqrt_one, mul_one] using hρ
  simpa only [nativeJetPlaneFamilyMass, one_pow, one_smul] using
    nativePositionPlane_smul_familyMass_le L m κ a ρ R ha hR 1 h U

/-- On the same ordinary tail, the two native input columns can be
combined at any fixed signed weights. The raw and per-row spatial masses
use the common native price before the incoming field normalization. -/
theorem routeB_receivingColumnData_of_trackMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (U : NativePositionWords L),
      (∀ m l k, (L.directions m l k).length ≤ 2) → PlaneRowsNeutral D L U →
      ∀ a A ρ B : ℝ, 1 ≤ a → 0 < A → a + 4 * Real.sqrt Γ ≤ A →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 → 2*A ≤ ρ →
      ENNReal.ofReal θ * ENNReal.ofReal (B * ‖g‖) ≤ 1/2 →
      nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (U 0) ≤ ENNReal.ofReal (B * ‖g‖) →
      nativeJetPlaneFamilyMass (L.degree 1) κ ρ R R (L.directions 1) (U 1) < ⊤ →
      let deg := nativePositionMarkedUntrimmedDegree L
      let col := nativePositionMarkedUntrimmedColors L
      let dirs := nativePositionMarkedUntrimmedDirections L
      let F := nativePositionMarkedUntrimmedRows L D g j U
      (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m l).variation) < ⊤) ∧
      nativeJetPlaneFamilyMass (L.degree 0) κ a R R (L.directions 0) (U 0) < ⊤ ∧
      (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) ∧
      (∀ l k, (dirs l k).length ≤ 2) ∧ nativeJetPlaneFamilyMass deg κ a R R dirs F < ⊤ := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hData⟩ := routeB_receivingUntrimmedData_of_incomingMass P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro i g j D R hz κ hκ hc I L U hDirs hNeu a A ρ B ha hA haA haA' hΓA hAρ
    hSmall hOrd hMark deg col dirs F
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hρ : 0 < ρ := by linarith
  have haρ : a ≤ ρ := by linarith only [haA', hA, hAρ]
  have hOrdA := (receivingPlaneMass_mono_price L U 0 hA.le (by linarith only [hA, hAρ]) hR).trans hOrd
  have hMarkA := (receivingPlaneMass_mono_price L U 1 (by positivity) hAρ hR).trans_lt hMark
  refine ⟨?_, (receivingPlaneMass_mono_price L U 0 (zero_le_one.trans ha) haρ hR).trans_lt
      (hOrd.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  · intro m
    fin_cases m
    · exact scaledSteinerMass_lt_top_of_planeFamilyMass (L.degree 0) (L.directions 0)
        (U 0) κ ρ R R hκ hρ hR (L.positive 0) (hOrd.trans_lt ENNReal.ofReal_lt_top).ne
    · exact markedFamilyMass_steiner_lt_top (L.degree 1) κ ρ R R hρ hR (L.directions 1) (U 1) hMark.ne
  · have hActivity :
        ENNReal.ofReal θ * nativeJetPlaneFamilyMass (L.degree 0) κ A R R (L.directions 0) (U 0) ≤
          ENNReal.ofReal θ * ENNReal.ofReal (B * ‖g‖) := by gcongr
    exact hData i g j hz κ hκ hc L U hDirs hNeu a A (zero_lt_one.trans_le ha)
      hA haA haA' hΓA (hOrdA.trans_lt ENNReal.ofReal_lt_top) (hActivity.trans hSmall) hMarkA

end TiltedIsing.Impl.Reference.Packet7R1
