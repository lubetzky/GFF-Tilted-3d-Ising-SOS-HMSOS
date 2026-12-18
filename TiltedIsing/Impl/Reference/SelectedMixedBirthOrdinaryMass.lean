-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedPlaneBirthTrimReserve
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PlaneAlignedMixedMass
import TiltedIsing.Impl.Reference.PlaneShortLagDegreeReserve
import TiltedIsing.Impl.Reference.PositionPlaneMarkedFinite
import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound
import TiltedIsing.Impl.Reference.QuarticRestartEstimates
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticRate
import TiltedIsing.Impl.Reference.GMT17PrintedComparison
import Mathlib.Tactic

/-! # One selected seed for the mixed-prefix masses and signed birth limits -/

public section

open Filter Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Start with the same ordinary seed that identifies the signed native
birth columns. On a common disc the native ordinary prefix and every
aligned chronological mixture have mass linear in the coupling. -/
theorem selectedNativeBirthColumns_planeLimit_and_mixedOrdinaryMass_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 ≤ G → 0 < cap →
      ∃ d κ ρ M : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20*Real.sqrt (6*G) ≤ ρ ∧ 0 < M ∧
      ENNReal.ofReal (512*G/(((24/25 : ℝ)^3*ρ)^2) * nativePositionPlaneTrimConstant κ) ≤ 1/100 ∧
      ∃ seed : (W.weights × DressedSourceParameter s.val b) → ball (0 : ℂ) d →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
      ∀ i (g : ball (0 : ℂ) d),
        let D := packet7C3SelectedChart P i
        let base := nativePositionOrdinaryTrackSeedLabels
        let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
        let Y := nativePositionPlaneTrack base D g.val 1 0 (seed i g)
        let mass (A : Σ I : Fin 2 → Type, NativePositionWordLabels I) (k : ℕ) (q : Fin 2) :=
          nativeJetPlaneFamilyMass (m := q.val) ((nativePositionTrackLabels A k).2.degree q)
            κ ρ (R k) (R k) ((nativePositionTrackLabels A k).2.directions q)
        let cut := nativePositionTrackLabels base 1
        let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
          ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
        let start := nativePositionPlaneWords_half common.2
          (nativePositionSumWords (0 : NativePositionWords base.2) (Y 1))
        let entry (k : ℕ) := (nativeStepRatio D g.val k, nativeDivisor D g.val (k+1),
          nativePositionPrescribedContacts D g.val 1 (k+1))
        let mixed (h : ℕ) := nativePositionPlanePrescribedTrack common D 0 start
          (fun k => if k < h then entry (k+1) else entry k)
        (∀ k, ‖nativeStepRatio D g.val k‖ ≤ 1/201 ∧
          mass base k 0 (Y k 0) ≤ ENNReal.ofReal (M * ‖g.val‖)) ∧
        (∀ h k, mass common k 0 (mixed h k 0) ≤ ENNReal.ofReal (M * ‖g.val‖)) ∧
        ∀ w t n,
          let B := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
          let U := nativePositionPlaneBirthTrack D g.val w t (seed i g) n
          let c := nativePositionPlaneMarkedTaylorContact B D g.val (t+n) U
            (nativePositionLocalPairColors (decide (w = 1)))
          Tendsto (fun L : ℝ => nativeBirthColumn D g.val w L (t+n) t) atTop
            (𝓝 (c / nativeSourceUnitAtomAmplitude D g.val (t+n+1) -
              if n = 0 then nativeCarry D t g.val else 0)) := by
  obtain ⟨S₁, hS₁, hBirth⟩ :=
    selectedNativeBirthColumns_tendsto_plane_of_proposition10_and_trimReserve support hsupport hPrinted
  obtain ⟨S₀, hS₀, hV2⟩ := GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sr, hSr, hRestart⟩ := selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, _, hRate⟩ :=
    packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
      support hsupport S₀ hS₀ ⟨Sr, hSr, fun _ _ _ P hs => hRestart P hs⟩ hV2 hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs G cap hG hCap
  obtain ⟨dQ, hdQ, Q, hQ, hQuartic⟩ :=
    selectedOrdinaryRunningQuartic_budget_of_incrementRate P (hRate W s b P (hs.trans (min_le_right ..)))
  obtain ⟨Γa, capA, hΓa, hcapA, hMixed⟩ := selectedPositionPlaneAlignedMixedPrefix_ordinaryMass_le_of_nativeMass P
  obtain ⟨θ, Γb, capB, hθ, hΓb, hcapB, hFinite⟩ :=
    selectedPositionPlaneTrack_markedMass_lt_top_of_ordinaryActivity P
  let Γ := max (6*G) (max Γa Γb)
  have hΓG : 6*G ≤ Γ := le_max_left ..
  have hΓA : Γa ≤ Γ := (le_max_left ..).trans (le_max_right ..)
  have hΓB : Γb ≤ Γ := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨d₀, κ, ρ, B, hd₀, hκ, hκcap, hρ, hWeight, hB, hTrim, seed, hMass, hLim⟩ :=
    hBirth P (hs.trans (min_le_left ..)) Γ (min cap (min capA capB)) (lt_min hCap (lt_min hcapA hcapB))
  have hWeight' (F : ℝ) (hF : F ≤ Γ) : 16*Real.sqrt F ≤ ρ := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF) (by norm_num : (0 : ℝ) ≤ 20)).trans hWeight
    linarith [Real.sqrt_nonneg F]
  have hTrimA : 512*Γa/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 := by
    have h := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓA (by norm_num)) (sq_nonneg ρ))
        (nativePositionPlaneTrimConstant_nonneg κ))).trans hTrim
    have ha : (1/25 : ℝ≥0∞) = ENNReal.ofReal (1/25 : ℝ) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [ha, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
    exact h.trans (by norm_num)
  obtain ⟨A, dA, hA, hdA, hBound⟩ := hMixed κ ρ hκ
    (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) hρ (hWeight' Γa hΓA) hTrimA Q B hQ hB.le
  let d := min d₀ (min dQ (min dA ((1/(2*θ))/B)))
  have hd : 0 < d := lt_min hd₀ (lt_min hdQ (lt_min hdA (by positivity)))
  let lift (g : ball (0 : ℂ) d) : ball (0 : ℂ) d₀ :=
    ⟨g.val, ball_subset_ball (min_le_left ..) g.property⟩
  refine ⟨d, κ, ρ, max A B, hd, hκ, hκcap.trans (min_le_left ..), hρ,
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓG) (by norm_num)).trans hWeight,
    hA.trans_le (le_max_left ..), nativePositionPlane_shortLagTrimReserve κ ρ Γ G hρ hG hΓG hTrim,
    fun i g => seed i (lift g), ?_⟩
  intro i g D base R Y mass cut common start entry mixed
  have hNorm := mem_ball_zero_iff.mp g.property
  have hz (k : ℕ) : ‖nativeStepRatio D g.val k‖ ≤ 1/201 := (hMass i (lift g) k).1
  have hOrd (k : ℕ) : mass base k 0 (Y k 0) ≤ ENNReal.ofReal (B*‖g.val‖) := (hMass i (lift g) k).2
  have hPrice : B * ‖g.val‖ ≤ 1/(2*θ) := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (hNorm.le.trans
      ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have hAct (k : ℕ) : ENNReal.ofReal θ * mass base k 0 (Y k 0) ≤ 1/2 := by
    refine (mul_le_mul' le_rfl (hOrd k)).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    have h : θ*(B*‖g.val‖) ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left hPrice hθ.le).trans_eq (by field_simp)
    simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal h
  have hSeed : mass base 0 1 (Y 0 1) < ⊤ := by
    change (∑' l : PEmpty.{1}, _) < ⊤
    rw [tsum_empty]
    exact ENNReal.zero_lt_top
  have hMFin : ∀ k, mass base k 1 (Y k 1) < ⊤ :=
    hFinite κ hκ (hκcap.trans ((min_le_right ..).trans (min_le_right ..))) ρ hρ (hWeight' Γb hΓB)
      i g.val 1 base (seed i (lift g)) (fun _ _ _ => Nat.zero_le _) hz
      (fun k => ⟨(hOrd k).trans_lt ENNReal.ofReal_lt_top, hAct k⟩) hSeed
  refine ⟨fun k => ⟨hz k, (hOrd k).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))⟩, ?_, hLim i (lift g)⟩
  intro h k
  have hQBound := (hQuartic i g.val (hNorm.trans_le ((min_le_right ..).trans (min_le_left ..)))).2.2
  have hMix := hBound i g.val 1 (seed i (lift g))
    (hNorm.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
    hz hQBound (fun k => ⟨hOrd k, hMFin k⟩) h k
  exact hMix.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))

end TiltedIsing.Impl.Reference.Packet7R1
