-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticVolume
public import TiltedIsing.Impl.Reference.PositionOrdinaryTrackSectorComparison
import all TiltedIsing.Impl.Reference.PositionOrdinaryRatioRun
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionOrdinarySector
import Mathlib.Tactic

/-! # The quartic volume limit on the compared ordinary receiving track -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary receiving comparison identifies the signed native quartic
limit with the raw plane contact at the actual outgoing divisor. -/
theorem selectedPositionQuartic_volume_of_ordinaryComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (u : ℝ → NativePositionWords base.2) (v : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let labels := (nativePositionTrackLabels base j).2
      let U := nativePositionTorusTrack base D g 0 u
      let Y := nativePositionPlaneTrack base D g 1 0 v
      let ζ := nativeDivisor D g (j+1)
      let Q := packet7C3Parameters D
      let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
      ‖g‖ < δ →
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let mask := nativeReceivingLowModeProjection c L j
        (∀ X, read (mask X) = read X) →
        HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (U j L) l))
          (read (mask (nativePositionTorusTrackTarget D g 1 0 j L 0)))) →
      (∀ᶠ L in atTop, ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U j L 0 - Y j 0)) atTop (𝓝 0) →
      nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y j 0) ≤
        ENNReal.ofReal (1/(8*θ)) →
      let p := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) ζ (Y j) 0
        (.inr nativePositionLocalQuarticColors)
      Tendsto (fun L : ℝ => (finiteLocalValues c L (V (j+1) L)).quartic) atTop
        (𝓝 ((Q.sqrtDisc : ℂ)^2 * (ζ^2 * p))) ∧
        p = nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr nativePositionLocalQuarticColors) ∧
        Tendsto (fun L : {L : ℝ // 0 < L} =>
          haveI : Fact (0 < T L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
          haveI : Fact (0 < R*T L.val) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
          let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
          nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L.val)
            (nativePositionTrimGeometryT (T L.val) R (inv_pos.mpr (pow_pos zero_lt_two _)))
            (nativeDivisor D g j) ζ (U j L.val) 0 lab -
            nativePositionKineticContacts D g (j+1) 0 lab)
          (comap Subtype.val atTop)
          (𝓝 (nativePositionPrescribedContacts D g 1 (j+1) 0 (.inr nativePositionLocalQuarticColors))) := by
  obtain ⟨θs, Γs, κs, hθs, hΓs, hκs, hShell⟩ :=
    selectedPositionOrdinaryTrack_contacts_and_comparison_succ_of_ordinaryComparison P
  obtain ⟨θq, Γq, κq, δ, hθq, hΓq, hκq, hδ, hQuartic⟩ :=
    selectedPositionQuartic_volume_of_receivingRows_and_contactLimit P
  let θ := max θs θq
  let Γ := max Γs Γq
  have hθ : 0 < θ := hθs.trans_le (le_max_left ..)
  have hΓ : 1 ≤ Γ := hΓs.trans (le_max_left ..)
  refine ⟨θ, Γ, min κs κq, δ, hθ, hΓ, lt_min hκs hκq, hδ, ?_⟩
  intro i g j base u v D c T R labels U Y ζ Q V hg hzin hzout κ ρ hκ hκcap hρ
    hDirs hRows hVac hComp hMass p
  have hρpos : 0 < ρ := (mul_pos (by norm_num : (0 : ℝ) < 20)
    (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hReserve (G : ℝ) (hG : G ≤ Γ) : 20 * Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hzin' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hzin.trans (by norm_num)
  have hζ : ζ ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    change ‖nativeDivisor D g (j+1) - 1‖ < 1
    rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
    exact hzout.trans_lt (by norm_num)
  let M := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (Y j 0)
  have hM : M < ⊤ := hMass.trans_lt ENNReal.ofReal_lt_top
  have hSmall : M.toReal < 1/(4*θs) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact h.trans_lt (one_div_lt_one_div_of_lt (by positivity)
      (by have := le_max_left θs θq; dsimp [θ]; linarith))
  have hLim := (hShell i g 1 j base u v hDirs hzin' hζ
    ((nativeDivisor_inv_norm_le_of_smallStepRatio D g j hzin).trans (by norm_num))
    ((nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hzout).trans (by norm_num))
    κ ρ hκ (hκcap.trans (min_le_left ..)) (hReserve Γs (le_max_left ..)) hM hSmall hComp).1
      (.inr nativePositionLocalQuarticColors)
  let A (L : ℝ) := ordinaryOnly labels (U j L 0)
  have hQ := hQuartic i g j hg hzin' hζ κ ρ hκ (hκcap.trans (min_le_right ..))
    (hReserve Γq (le_max_right ..)) labels A
    (nativePositionTrackLabels_directions_length_le_two base hDirs j)
  have h : (Tendsto (fun L : ℝ => (finiteLocalValues c L (V (j+1) L)).quartic) atTop
      (𝓝 ((Q.sqrtDisc : ℂ)^2 * (ζ^2 * p)))) ∧
      p = nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr nativePositionLocalQuarticColors) := by
    refine hQ ?_ hVac ?_ ?_ p ?_
    · filter_upwards [hRows] with L hL hT read hRead
      simpa only [A, ordinaryOnly, Fin.cases_zero, nativePositionTorusTrackRow,
        nativePositionTorusTrackTarget, ite_eq_left rfl, ite_true, Nat.zero_add] using hL hT read hRead
    · have hSlots (l : (nativePositionTrackLabels base j).1 0) :
          Nonempty (Fin (labels.degree 0 l) ⊕ Fin 0) :=
        ⟨.inl ⟨0, labels.positive 0 l⟩⟩
      let E := ENNReal.ofReal (1/(8*θ))
      have hE : 0 < E := ENNReal.ofReal_pos.mpr (by positivity)
      have hPrice := nativeJetFamilyMassAt_price_eventually_le_of_comparison
        (labels.degree 0) (labels.even 0) hSlots (labels.directions 0) T κ ρ ρ R
        hκ.le hρpos.le le_rfl (fun L => U j L 0) (Y j 0) hComp E hE
      filter_upwards [hPrice] with L hL
      have hθq' : θq ≤ θ := le_max_right ..
      change ENNReal.ofReal θq * nativeJetFamilyMassAt (labels.degree 0) (T L) κ ρ R R
        (labels.directions 0) (U j L 0) ≤ 1/2
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hθq') (hL.trans (add_le_add hMass le_rfl))).trans ?_
      dsimp [E]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hθ.le]
      rw [show θ * (1/(8*θ) + 1/(8*θ)) = 1/4 by field_simp <;> ring]
      norm_num [ENNReal.ofReal_div_of_pos]
    · exact Eventually.of_forall fun L _ l => by
        rw [show A L 1 l = 0 from rfl]
        simp
    · refine hLim.congr (fun L => ?_)
      apply nativePositionShellTaylorContacts_zero_congr
      rfl
  refine ⟨h.1, h.2, ?_⟩
  change Tendsto _ _ (𝓝 p) at hLim

  rw [h.2] at hLim
  change Tendsto _ _
    (𝓝 (nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr nativePositionLocalQuarticColors)))
  simpa only [nativePositionKineticContacts, Fin.cases_zero, sub_zero] using hLim

end TiltedIsing.Impl.Reference.Packet7R1
