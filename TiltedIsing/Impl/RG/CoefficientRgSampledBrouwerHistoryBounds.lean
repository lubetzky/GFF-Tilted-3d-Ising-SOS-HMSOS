-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledTwoHistoryPremise
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedHistorySolve
import TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # A flat-history comparison at the sampled matching point -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology
open scoped ENNReal

/-- At the flat history the size estimate can be evaluated at arbitrarily
small enlargements of the initial quartic amplitude. This preserves the
sharp endpoint term even when the initial quartic vanishes
(the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem coefficientRgSampledFlatForcing_le_of_twoHistory
    (B : SourceCriticalHistory → ℕ → JetFlowLocalVector) {s δ C r t : ℝ}
    (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (ht : |t| < r)
    (hB : ∀ e : ℝ, 0 < e → e ≤ r → CoefficientRgSampledTwoHistoryBounds B s e 0 δ C) :
    ∀ j, criticalFlowHistoryWeight j * ‖B (sourceCriticalHistoryOfCoordinates t 0) j‖ ≤
      C * (δ + s * |t| + t ^ 2) := by
  have hReal : SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t 0) := by
    rw [sourceCriticalHistoryReal_iff_coordinates]
    simp [CriticalTailReal]
  let e (n : ℕ) := |t| + (r - |t|) * (1 / ((n : ℝ) + 1))
  have hgap : 0 < r - |t| := sub_pos.mpr ht
  have he (n : ℕ) : 0 < e n :=
    add_pos_of_nonneg_of_pos (abs_nonneg t) (mul_pos hgap (by positivity))
  have hle (n : ℕ) : |t| ≤ e n := le_add_of_nonneg_right (by positivity)
  have hr (n : ℕ) : e n ≤ r := by
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one₀ (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have := mul_le_mul_of_nonneg_left hn hgap.le
    dsimp only [e]
    linarith
  have heLim : Tendsto e atTop (𝓝 |t|) := by
    simpa [e] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r - |t|))
  have hLim : Tendsto (fun n => C * (δ + e n * s + e n ^ 2)) atTop
      (𝓝 (C * (δ + s * |t| + t ^ 2))) := by
    simpa only [mul_comm |t| s, sq_abs] using
      ((tendsto_const_nhds.add (heLim.mul_const s)).add (heLim.pow 2)).const_mul C
  intro j
  apply ge_of_tendsto hLim
  filter_upwards with n
  have hSmall : SourceCriticalHistorySmall (sourceCriticalHistoryOfCoordinates t 0) (e n) 0 :=
    sourceCriticalHistorySmall_of_coordinates le_rfl (he n).le (by simpa using hle n) 0 (by simp)
  have hn := (hB (e n) (he n) (hr n)).1 _ hReal hSmall
  have he₀ := (he n).le
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  simpa only [zero_add] using (le_iSup _ j).trans hn

/-- Any small real forward solution of the actual sampled compensated
interaction inherits the sharp flat-history bound and is the unique
small solution in its coordinate ball (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem coefficientRgSampledBrouwerHistory_weighted_of_twoHistory
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (hV : V.PhysicalReal)
    {t ε ρ δ C r : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (ht' : |t| < r) (hε : 0 < ε) (hεr : ε ≤ r)
    (x : SourceCriticalCoordinates) (hx : ‖x‖ ≤ ρ)
    (hReal : SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x))
    (hStep : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
      (sourceCriticalHistoryOfCoordinates t x)) :
    let s := infraredScale (criticalHalfCutoff D).shell 0
    let B := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta D V H j)
    (∀ e u : ℝ, 0 < e → e ≤ r → 0 ≤ u → CoefficientRgSampledTwoHistoryBounds B s e u δ C) →
    criticalTailConstant * (C * (δ + ε * (ρ + s) + ε ^ 2)) ≤ ρ / 2 →
    criticalTailConstant * (C * (ε + s + δ / ε)) ≤ 1 / 2 →
    ‖x‖ ≤ (2 * criticalTailConstant * C) * (δ + s * |t| + t ^ 2) ∧
    ∀ x', ‖x'‖ ≤ ρ → SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x') →
      SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
        (sourceCriticalHistoryOfCoordinates t x') → x' = x := by
  intro s B hB hContractSize hContractLip
  have hs : 0 ≤ s := (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
  obtain ⟨hSize, hLip⟩ := hB ε ρ hε hεr hρ
  obtain ⟨x₀, _, _, _, hUnique, hWeighted⟩ := sourceSampledCausalCritical_existsUnique_of_twoHistory
    D V hV hρ hρε (by positivity : 0 ≤ C * (δ + ε * (ρ + s) + ε ^ 2))
    (by positivity : 0 ≤ C * (ε + s + δ / ε)) ht hContractSize hContractLip hSize hLip
  have he := hUnique x hx hReal hStep
  subst x₀
  have hFlat := coefficientRgSampledFlatForcing_le_of_twoHistory B hs hδ hC ht'
    (fun e he her => hB e 0 he her le_rfl)
  refine ⟨(hWeighted _ hFlat).trans_eq (by ring), hUnique⟩

end TiltedIsing.Impl.RG
