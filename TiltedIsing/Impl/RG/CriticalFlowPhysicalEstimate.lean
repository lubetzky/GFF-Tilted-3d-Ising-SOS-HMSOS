-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
public import TiltedIsing.Impl.RG.CriticalFlowMatchingShell
import Mathlib.Tactic

/-! # Quantitative physical fixed point, Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section
open Filter
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG

/-- A flat input with no initial interaction has the sharper forcing
bound by applying the uniform two-history size estimate at the actual
quartic size. The case t=0 follows by taking the bound at arbitrarily
small positive history radii. -/
theorem sourceCriticalFlatZeroEndpoint_le_of_uniformTwoHistory
    (D : AdaptedInfraredCutoffData)
    {ε C t : ℝ} (hε : 0 < ε) (hC : 0 < C) (ht : |t| ≤ ε)
    (hzero : ∀ e : ℝ, 0 < e → e ≤ ε →
      SourceCausalCriticalTwoHistory D (JetKernel.zero D.shell.p)
        e 0 0 C) (j : ℕ) :
    criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (sourceSampledCausalCriticalBeta D (JetKernel.zero D.shell.p)
        (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
      C * (infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2) := by
  let H := sourceCriticalHistoryOfCoordinates t 0
  let s := infraredScale (criticalHalfCutoff D).shell 0
  let L := criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
    (sourceSampledCausalCriticalBeta D (JetKernel.zero D.shell.p) H j)‖
  have hs : 0 ≤ s := (div_pos (criticalHalfCutoff D).shell.dStar.property (by positivity)).le
  have hr : SourceCriticalHistoryReal H := (sourceCriticalHistoryReal_iff_coordinates t 0).mpr
    (by simp [CriticalTailReal])
  have hB (e : ℝ) (he : 0 < e) (heε : e ≤ ε) (hte : |t| ≤ e) :
      L ≤ C * (e * s + e ^ 2) := by
    have hsmall : SourceCriticalHistorySmall H e 0 :=
      sourceCriticalHistorySmall_of_coordinates le_rfl he.le (by simpa using hte) 0 (by simp)
    have hb := (hzero e he heε).1 H hr hsmall
    have hj' := le_iSup (fun k => ENNReal.ofReal (criticalFlowHistoryWeight k *
      ‖jetFlowLocalEncode (sourceSampledCausalCriticalBeta D
        (JetKernel.zero D.shell.p) H k)‖)) j
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hj'.trans (by simpa only [zero_add] using hb))
  change L ≤ C * (s * |t| + t ^ 2)
  by_cases ht0 : t = 0
  · simp only [ht0, abs_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    by_contra! hL
    let e := min ε (L / (2 * C * (s + ε)))
    have he : 0 < e := lt_min hε (by positivity)
    have heε : e ≤ ε := min_le_left _ _
    have he' : e ≤ L / (2 * C * (s + ε)) := min_le_right _ _
    have heb : e * (2 * C * (s + ε)) ≤ L :=
      (le_div_iff₀ (by positivity : 0 < 2 * C * (s + ε))).mp he'
    have hBe := hB e he heε (by simpa [ht0] using he.le)
    have h2 := mul_le_mul_of_nonneg_left heε (mul_nonneg hC.le he.le)
    nlinarith only [heb, hBe, h2, hL]
  · simpa only [sq_abs, mul_comm (|t|) s] using hB |t| (abs_pos.mpr ht0) ht le_rfl

/-- Converting the actual flat-forcing bound to the physical decay and
limit estimates on the same real solution. The source tree comparison
supplies the bound on the flat force. -/
theorem sourceCriticalFlow_decay_of_twoHistory_and_flatBound
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal)
    {ε ρ δ C t C₀ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V₀ ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2)
    (hflat : ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (sourceSampledCausalCriticalBeta D V₀
        (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
        C₀ * (δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2)) :
    let B := sourceSampledCausalCriticalBeta D V₀
    let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
    let C' := (2 + criticalFlowHistoryDecayConstant) * (2 * (criticalTailConstant * C₀))
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∃ ℓ : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
        Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 ℓ) ∧
        (∀ j, ‖criticalHistoryQuadratic x j‖ +
          |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
          |criticalHistoryQuartic t x.2.2 j - ℓ| ≤ C' * a * criticalTailRatio ^ j) ∧
        |ℓ - t| ≤ C' * a := by
  let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
  obtain ⟨x, hx, hr, hstep, hu, hnorm⟩ := sourceCriticalFlow_existsUnique_of_twoHistory
    D V₀ hV₀ hε hρ hρε hC hδ ht hest hsize hlip
  have hM := hnorm (C₀ * a) hflat
  obtain ⟨hq, hquartic, hdecay, hlimit⟩ := criticalHistory_decay_estimate_of_weighted_bound t x hM
  refine ⟨x, hx, hr, hstep, hu, _, hq, hquartic, ?_, ?_⟩
  · intro j
    convert hdecay j using 1
    ring
  · apply hlimit.trans
    change criticalFlowHistoryDecayConstant * (2 * (criticalTailConstant * (C₀ * a))) ≤ _
    have hp : 0 ≤ 2 * (criticalTailConstant * (C₀ * a)) := (norm_nonneg x).trans hM
    calc
      _ ≤ (2 + criticalFlowHistoryDecayConstant) * (2 * (criticalTailConstant * (C₀ * a))) :=
        mul_le_mul_of_nonneg_right (by linarith) hp
      _ = _ := by ring

end TiltedIsing.Impl.RG

/-!
## Statements

### `sourceCriticalFlatZeroEndpoint_le_of_uniformTwoHistory`

```lean
theorem sourceCriticalFlatZeroEndpoint_le_of_uniformTwoHistory
    (D : AdaptedInfraredCutoffData)
    {ε C t : ℝ} (hε : 0 < ε) (hC : 0 < C) (ht : |t| ≤ ε)
    (hzero : ∀ e : ℝ, 0 < e → e ≤ ε →
      SourceCausalCriticalTwoHistory D (JetKernel.zero D.shell.p)
        e 0 0 C) (j : ℕ) :
    criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (sourceSampledCausalCriticalBeta D (JetKernel.zero D.shell.p)
        (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
      C * (infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2)
```

See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]. The uniform two-history size bound at zero initial endpoint supplies the curvature and pure-reference contributions. The constant works for arbitrarily small positive radii and gives the t=0 estimate.

### `sourceCriticalFlow_decay_of_twoHistory_and_flatBound`

```lean
theorem sourceCriticalFlow_decay_of_twoHistory_and_flatBound
    (D : AdaptedInfraredCutoffData)
    (V₀ : JetKernel D.shell.p) (hV₀ : V₀.PhysicalReal)
    {ε ρ δ C t C₀ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (hC : 0 < C) (hδ : 0 ≤ δ)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (hest : SourceCausalCriticalTwoHistory D V₀ ε ρ δ C)
    (hsize : criticalTailConstant * (C * (δ + ε * (ρ + infraredScale (criticalHalfCutoff D).shell 0) + ε ^ 2)) ≤ ρ / 2)
    (hlip : criticalTailConstant * (C * (ε + infraredScale (criticalHalfCutoff D).shell 0 + δ / ε)) ≤ 1 / 2)
    (hflat : ∀ j, criticalFlowHistoryWeight j * ‖jetFlowLocalEncode
      (sourceSampledCausalCriticalBeta D V₀
        (sourceCriticalHistoryOfCoordinates t 0) j)‖ ≤
        C₀ * (δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2)) :
    let B := sourceSampledCausalCriticalBeta D V₀
    let a := δ + infraredScale (criticalHalfCutoff D).shell 0 * |t| + t ^ 2
    let C' := (2 + criticalFlowHistoryDecayConstant) * (2 * (criticalTailConstant * C₀))
    ∃ x : SourceCriticalCoordinates, ‖x‖ ≤ ρ ∧
      SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
      SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
      (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ ρ →
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
        SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
      ∃ ℓ : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
        Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 ℓ) ∧
        (∀ j, ‖criticalHistoryQuadratic x j‖ +
          |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
          |criticalHistoryQuartic t x.2.2 j - ℓ| ≤ C' * a * criticalTailRatio ^ j) ∧
        |ℓ - t| ≤ C' * a
```

Eq. (5.19) [`eq:critical-flow-estimate`]. The bound on the physical forcing at the flat history is a premise of this helper. The conclusion gives the limit and three pointwise decays on the same unique solution.

-/
