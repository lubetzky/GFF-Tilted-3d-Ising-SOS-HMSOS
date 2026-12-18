-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowBrouwer
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import Mathlib.Tactic

/-! # Scaled initial data for the selected-point matching map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem packetFour_fourfoldReadout_mass {p : Fin 2 → ℝ × ℝ}
    (J : JetKernel p) (s : ℝ) (w : Fin 2) :
    (J.localReadout (s / 2)).nu w = 4 * (J.localReadout (2 * s)).nu w := by
  have h := criticalComplexLocalReadout_halfScale_mass J (2*s) w
  rw [show (2*s)/2 = s by ring] at h
  rw [criticalComplexLocalReadout_halfScale_mass, h]
  ring

private theorem packetFour_scaledPlus_add
    (A B : JetLocalCoefficients) (n : ℂ) (v₀ v₁ : ℂ)
    (hn : B.nu 0 = 4 * n) (hv₀ : B.slope 0 0 = v₀) (hv₁ : B.slope 0 1 = v₁) :
    let L := A.add B
    packetFourMatchingParameter (criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2)) =
      (n,v₀,v₁) + (A.nu 0 / 4, A.slope 0 0, A.slope 0 1) := by
  intro L
  apply Prod.ext
  · change (A.nu 0 + B.nu 0) / 4 = n + A.nu 0 / 4
    rw [hn]
    ring
  · exact Prod.ext (by change A.slope 0 0 + B.slope 0 0 = v₀ + A.slope 0 0; rw [hv₀, add_comm])
      (by change A.slope 0 1 + B.slope 0 1 = v₁ + A.slope 0 1; rw [hv₁, add_comm])

/-- Read the initial plus jets in the compensator's coordinates. The
constant part of the compensator has size `4y₀` at one quarter of the
outer cutoff. The quartic is the quartic of the corrected remainder. -/
theorem physicalPacketFour_matchingReadout_of_compensatorRemainder
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) (y : PhysicalChartParameter)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : U.FiniteAt κ ρ s) :
    let V := coefficientRgCompensatedInitialInteraction U (2 * s) y
    let L := V.localReadout (s / 2)
    let L₀ := U.localReadout s
    packetFourMatchingParameter (criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2)) =
      y + ((L₀.nu 0 / 2), ((L₀.slope 0 0), (L₀.slope 0 1))) ∧ L.quartic = L₀.quartic := by
  intro V L L₀
  let J := JetKernel.localize p (2 * s) (coefficientRgCompensatingJet y)
  have hJ : J.FiniteAt κ ρ s :=
    (JetKernel.localize_isOnsite p (2*s) (coefficientRgCompensatingJet y)).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt p (2*s) (coefficientRgCompensatingJet y)) κ ρ s
  let A := U.localReadout (s/2)
  let B := J.localReadout (s/2)
  have hL : L = A.add B := hU.localReadout_add hJ hκ hρ hs (s/2)
  have hJOrig : J.localReadout (2*s) = coefficientRgCompensatingJet y :=
    JetKernel.localReadout_localize _ _ (by positivity) _
  have hn : B.nu 0 = 4*y.1 := by
    change (J.localReadout (s/2)).nu 0 = _
    rw [packetFour_fourfoldReadout_mass, hJOrig]
    simp [coefficientRgCompensatingJet]
  have hv₀ : B.slope 0 0 = y.2.1 := by
    have h := congrArg (fun k : JetLocalCoefficients => k.slope 0 0) hJOrig
    simpa [coefficientRgCompensatingJet, B, JetKernel.localReadout] using h
  have hv₁ : B.slope 0 1 = y.2.2 := by
    have h := congrArg (fun k : JetLocalCoefficients => k.slope 0 1) hJOrig
    simpa [coefficientRgCompensatingJet, B, JetKernel.localReadout] using h
  have hq : B.quartic = 0 := congrArg JetLocalCoefficients.quartic hJOrig
  have hMass : A.nu 0 / 4 = (U.localReadout s).nu 0 / 2 := by
    change (U.localReadout (s/2)).nu 0 / 4 = _
    rw [criticalComplexLocalReadout_halfScale_mass]
    ring
  constructor
  · change packetFourMatchingParameter (criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2)) = _
    rw [hL]
    have he := packetFour_scaledPlus_add A B y.1 y.2.1 y.2.2 hn hv₀ hv₁
    rw [hMass] at he
    exact he
  · change L.quartic = _
    rw [hL]
    change A.quartic + B.quartic = A.quartic
    rw [hq, add_zero]

/-- A norm bound on the corrected remainder pays both the correction to
the moving matching map and the initial quartic in the history. -/
theorem physicalPacketFour_coldReadout_le_of_remainderNorm
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C > 0, ∀ (D : AdaptedInfraredCutoffData) (U : JetKernel D.shell.p)
      (y : PhysicalChartParameter) (ρ d : ℝ), 1 ≤ ρ → 0 ≤ d →
    let s := infraredScale D.shell 0
    let V := coefficientRgCompensatedInitialInteraction U (2 * s) y
    let L := V.localReadout (infraredScale (criticalHalfCutoff D).shell 0)
    U.normAt κ ρ s ≤ ENNReal.ofReal d →
    ‖packetFourMatchingParameter (criticalPlusQuadratic (L.nu, fun wa => L.slope wa.1 wa.2)) - y‖ ≤
      C * d ∧ |L.quartic.re| ≤ C * d := by
  obtain ⟨C, hC, hRead⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨C, hC, ?_⟩
  intro D U y ρ d hρ hd s V L hU
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hf : U.FiniteAt κ ρ s := hU.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hL, hQ⟩ := physicalPacketFour_matchingReadout_of_compensatorRemainder U y hκ hρ' hs hf
  have hScale : infraredScale (criticalHalfCutoff D).shell 0 = s / 2 := by
    dsimp only [s]
    rw [criticalHalfCutoff_scale, infraredScale_succ]
  dsimp only [L, V]
  rw [hScale]
  let L₀ := U.localReadout s
  have hC' : 0 ≤ C * ρ⁻¹ ^ 2 := by positivity
  have hR := (hRead D.shell.p U ρ s hρ hs hf).trans
    (mul_le_mul_right hU (ENNReal.ofReal (C * ρ⁻¹ ^ 2)))
  rw [← ENNReal.ofReal_mul hC'] at hR
  have hM : ‖jetFlowLocalEncode L₀‖ ≤ C * d := by
    refine (jetFlowLocalEncode_norm_le_magnitude L₀).trans
      (((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC' hd)).mp hR).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd
      (pow_le_one₀ (inv_nonneg.mpr hρ'.le) (inv_le_one_of_one_le₀ hρ))) hC.le
  rw [hL, add_sub_cancel_left, hQ]
  refine ⟨?_, (Complex.abs_re_le_norm _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans hM))⟩
  apply max_le
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_le_self (norm_nonneg _) (by norm_num)).trans
      ((norm_le_pi_norm L₀.nu 0).trans ((norm_fst_le _).trans hM))
  · apply max_le
    · exact (norm_le_pi_norm (L₀.slope 0) 0).trans
        ((norm_le_pi_norm L₀.slope 0).trans ((norm_fst_le _).trans ((norm_snd_le _).trans hM)))
    · exact (norm_le_pi_norm (L₀.slope 0) 1).trans
        ((norm_le_pi_norm L₀.slope 0).trans ((norm_fst_le _).trans ((norm_snd_le _).trans hM)))

end TiltedIsing.Impl.RG.Packet3
