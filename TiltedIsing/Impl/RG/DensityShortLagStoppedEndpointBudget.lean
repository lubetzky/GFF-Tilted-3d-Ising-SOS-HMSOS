-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagLinearPairing
public import TiltedIsing.Impl.RG.RouteBPhysicalHistoryPrices
public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import TiltedIsing.Impl.RG.RouteBProjectedOrdinaryEndpoint
public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsOn
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open scoped ENNReal

/-- The corrected germ and the causal history price all ordinary endpoints
in the linear and physical runs at the same stopped temperature scale. -/
theorem packet8_shortLagOrdinaryEndpointBudget_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {C : JetFlowConstants} (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hRate : 12 * κ ≤ C.κ / 8) (hDegree : b ≤ C.ρ) :
    ∃ Q > (0 : ℝ), Packet8AtomicEventuallyOn P fun {β x y _ hx} A _ =>
      let T := A.trajectory
      let d := P.nativeScale β ⟨(x, y), hx⟩
      let Z := (packet8NativeRunYLinearPairing T).withoutSources
      let Y := (packet8NativeRunYPhysical T).withoutSources
      0 ≤ d ∧ (∀ j, Z.OrdinaryEndpointBudget κ b j Set.univ (Q * d) ∧
        Y.OrdinaryEndpointBudget κ b j Set.univ (Q * d)) := by
  let S := P.hRun.selection
  let σ := S.s.val / 2
  obtain ⟨hρ, a, K, R, _, hSpace, hCorrected⟩ := hEnvelope
  have hScaled : P188.Along S fun _ T =>
      P188.Corrected T a ⟨1, one_pos⟩ K R ∧ infraredScale T.native.shell 0 = σ := by
    unfold P188.Along at hCorrected ⊢
    filter_upwards [hCorrected] with β hAt
    intro hb ξ i sites
    exact ⟨hAt hb ξ i sites, (P188.run S β hb ξ i sites).nativeScale_zero_eq⟩
  obtain ⟨βgerm, hGerm⟩ := along_stopped P.hRun hScaled
  obtain ⟨Cflow, B, M, Kflow, cPlanar, Cp, hB, _, _, _, _, _, hAlong⟩ := hCaps
  obtain ⟨βflow, hFlow⟩ := along_stopped P.hRun hAlong
  obtain ⟨B₀, q, hq, hUpper⟩ := P.nativeScale_decay
  obtain ⟨βcold, hCold⟩ := eventually_atTop.mp (hUpper.and
    ((firstBulkRate_tendsto_zero B₀ q hq).eventually_le_const one_pos))
  have hσ : 0 < σ := half_pos S.s.property
  have hσ₁ : σ ≤ 1 := by
    have hRoot := (le_mul_of_one_le_left (Real.sqrt_nonneg σ) C.rho_ge_one).trans hρ
    simpa only [one_pow] using (Real.sqrt_le_iff.mp hRoot).2
  let Q := max (4 * (σ ^ 2)⁻¹ * K.val) (3 * B)
  refine ⟨Q, (mul_pos (by norm_num) hB).trans_le (le_max_right ..), ?_⟩
  filter_upwards [eventually_ge_atTop βgerm, eventually_ge_atTop βflow,
    eventually_ge_atTop βcold] with β₀ hβgerm hβflow hβcold
  intro hbase β hβ hbβ x y hx T d Z Y
  obtain ⟨hCorr, hScale⟩ := hGerm β₀ hβgerm β hβ hbβ x y hx
  obtain ⟨hT, hCausal⟩ := hFlow β₀ hβflow β hβ hbβ x y hx
  have hd : 0 ≤ d := by
    obtain ⟨⟨_, _, O, _, _, _, hRate, _, _⟩, _⟩ := hCausal
    exact O.dBeta_pos.le.trans hRate
  obtain ⟨hRateUpper, hLimit⟩ := hCold β (hβcold.trans ((le_max_right ..).trans hβ))
  have hd₁ : d ≤ 1 := (hRateUpper ⟨(x,y), hx⟩).trans hLimit
  have hd₂ : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd₁)]
  have hOrd := packet8RouteBPhysical_ordinaryEndpoint_le_of_corrected T hCorr hκ hb
    (by rw [hScale]; exact hσ₁)
    (by rw [hScale]; exact (mul_le_mul_of_nonneg_right hRate (Real.sqrt_nonneg _)).trans hSpace)
    (by rw [hScale]; exact (mul_le_mul_of_nonneg_right hDegree (Real.sqrt_nonneg _)).trans hρ)
  rw [hScale] at hOrd
  have hEndpoint : wickJoinedNormAt (packet8NativeRunYPhysical T).ordinary κ b
      (infraredScale T.native.shell 0) ≤ ENNReal.ofReal (Q * d) := by
    rw [hScale]
    exact hOrd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) hd))
  have hHistory (j : ℕ) : ‖(Y.history j).1‖ + ‖(Y.history j).2‖ ≤ Q * d := by
    obtain ⟨hQuartic, hz, _⟩ := p8YPhysical_historyPrices_of_causalCaps T hT Cflow hB.le hCausal j
    calc
      _ ≤ 2 * B * d + B * d ^ 2 := add_le_add hQuartic hz
      _ ≤ 3 * B * d := by nlinarith only [mul_le_mul_of_nonneg_left hd₂ hB.le]
      _ ≤ Q * d := mul_le_mul_of_nonneg_right (le_max_right ..) hd
  exact ⟨hd, fun j => ⟨⟨fun _ => hEndpoint, fun t _ _ => hHistory t⟩,
    ⟨fun _ => hEndpoint, fun t _ _ => hHistory t⟩⟩⟩

end TiltedIsing.Impl.RG.Weak51
