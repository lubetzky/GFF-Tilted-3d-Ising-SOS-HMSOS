-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.BrouwerFixedPoint
public import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
public import TiltedIsing.Impl.RG.MatchedBulkFlowMatchedJets
import Mathlib.Tactic

/-! # Finite-dimensional matching, the proof of Theorem 5.29 [`thm:matched-bulk-flow`] -/

public section
namespace TiltedIsing.Impl.RG

/-- The consequence of Brouwer fixed point used in the proof of Theorem 5.29 [`thm:matched-bulk-flow`], restricted to
the closed Euclidean balls in the real chart `ℂ × ℂ × ℂ`. -/
@[expose] noncomputable def MatchedBulkFlowChartBrouwer : Prop :=
  ∀ (r : ℝ) (Φ : PhysicalChartParameter → PhysicalChartParameter),
    0 < r →
    ContinuousOn Φ {y | physicalChartParameterNorm y ≤ r} →
    Set.MapsTo Φ {y | physicalChartParameterNorm y ≤ r} {y | physicalChartParameterNorm y ≤ r} →
    ∃ y, physicalChartParameterNorm y ≤ r ∧ Φ y = y

private theorem chartNorm_nonneg (y : PhysicalChartParameter) : 0 ≤ physicalChartParameterNorm y := Real.sqrt_nonneg _

private theorem chartNorm_sq (y : PhysicalChartParameter) : physicalChartParameterNorm y ^ 2 = ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem chartNorm_smul (t : ℝ) (y : PhysicalChartParameter) : physicalChartParameterNorm (t • y) = |t| * physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have : ‖(t • y).1‖ ^ 2 + ‖(t • y).2.1‖ ^ 2 + ‖(t • y).2.2‖ ^ 2
      = t ^ 2 * (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := by
    simp [mul_pow]; ring
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

private theorem chartNorm_add (x y : PhysicalChartParameter) : physicalChartParameterNorm (x + y) ≤ physicalChartParameterNorm x + physicalChartParameterNorm y := by
  have hx := chartNorm_sq x
  have hy := chartNorm_sq y
  have h1 := norm_add_le x.1 y.1
  have h2 := norm_add_le x.2.1 y.2.1
  have h3 := norm_add_le x.2.2 y.2.2
  have cs : ‖x.1‖ * ‖y.1‖ + ‖x.2.1‖ * ‖y.2.1‖ + ‖x.2.2‖ * ‖y.2.2‖ ≤ physicalChartParameterNorm x * physicalChartParameterNorm y := by
    apply abs_le_of_sq_le_sq' _ (mul_nonneg (chartNorm_nonneg x) (chartNorm_nonneg y)) |>.2
    rw [mul_pow, hx, hy]
    nlinarith [sq_nonneg (‖x.1‖ * ‖y.2.1‖ - ‖x.2.1‖ * ‖y.1‖),
      sq_nonneg (‖x.1‖ * ‖y.2.2‖ - ‖x.2.2‖ * ‖y.1‖),
      sq_nonneg (‖x.2.1‖ * ‖y.2.2‖ - ‖x.2.2‖ * ‖y.2.1‖)]
  apply abs_le_of_sq_le_sq' _ (by have := chartNorm_nonneg x; have := chartNorm_nonneg y; positivity) |>.2
  rw [chartNorm_sq]
  have a1 := norm_nonneg x.1
  have a2 := norm_nonneg x.2.1
  have a3 := norm_nonneg x.2.2
  have b1 := norm_nonneg y.1
  have b2 := norm_nonneg y.2.1
  have b3 := norm_nonneg y.2.2
  simp only [Prod.fst_add, Prod.snd_add]
  nlinarith [mul_le_mul h1 h1 (norm_nonneg _) (by positivity),
    mul_le_mul h2 h2 (norm_nonneg _) (by positivity),
    mul_le_mul h3 h3 (norm_nonneg _) (by positivity)]

private theorem chartBall_convex (r : ℝ) : Convex ℝ {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ r} := by
  intro x hx y hy a b ha hb hab
  show physicalChartParameterNorm (a • x + b • y) ≤ r
  calc physicalChartParameterNorm (a • x + b • y) ≤ physicalChartParameterNorm (a • x) + physicalChartParameterNorm (b • y) := chartNorm_add _ _
    _ = a * physicalChartParameterNorm x + b * physicalChartParameterNorm y := by rw [chartNorm_smul, chartNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := by
        have : physicalChartParameterNorm x ≤ r := hx
        have : physicalChartParameterNorm y ≤ r := hy
        gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- The real finite-dimensional Brouwer input applies to the physical chart ball. -/
theorem matchedBulkFlowChartBrouwer_of_input :
    BrouwerFixedPointInput → MatchedBulkFlowChartBrouwer := by
  intro hB r Φ hr hΦ hmaps
  have hne : {y : PhysicalChartParameter | physicalChartParameterNorm y ≤ r}.Nonempty :=
    ⟨0, by simp [physicalChartParameterNorm, hr.le]⟩
  exact hB PhysicalChartParameter _ Φ (matchedBulkFlow_chartBall_isCompact r)
    (chartBall_convex r) hne hΦ hmaps

/-- A continuous chart map with the stated uniform margin has a fixed
point in the smaller ball, conditional on the finite-dimensional input.
The zero-radius case follows directly from the size bound. -/
theorem matchedBulkFlow_fixedPoint_of_brouwer
    (hB : BrouwerFixedPointInput)
    (Φ : PhysicalChartParameter → PhysicalChartParameter) (s₀ b C d M : ℝ)
    (hd : 0 ≤ d) (hM : C < M) (hMd : 0 ≤ M * d)
    (hchart : M * d < b * s₀)
    (hΦ : ContinuousOn Φ {y | physicalChartParameterNorm y ≤ b * s₀})
    (hsmall : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      physicalChartParameterNorm (Φ y) ≤ C * d) :
    ∃ y, physicalChartParameterNorm y ≤ M * d ∧ Φ y = y := by
  have hs := matchedBulkFlow_mapsTo_of_matchingMap Φ s₀ b C d M hd hM hchart hsmall
  rcases hMd.eq_or_lt with hzero | hpos
  · have h0 : physicalChartParameterNorm 0 ≤ M * d := by
      simp [physicalChartParameterNorm, ← hzero]
    refine ⟨0, h0, norm_le_zero_iff.mp ?_⟩
    exact (physicalChartParameter_norm_le_chartNorm (Φ 0)).trans ((hs h0).trans_eq hzero.symm)
  · exact matchedBulkFlowChartBrouwer_of_input hB _ Φ hpos (hΦ.mono fun _ hy => hy.trans hchart.le) hs

/-- A fixed point in the smaller chart ball matches both flavor jets
of the physical interaction, conditional on the same Brouwer input. -/
theorem matchedBulkFlow_initialQuadratic_of_brouwer
    (hB : BrouwerFixedPointInput)
    (s₀ b d M C : ℝ) (hs₀ : 0 < s₀) (hd : 0 ≤ d)
    (hM : 3 * (C + 1) < M) (hMpos : 0 ≤ M) (hchart : M * d < b * s₀)
    (physical tuned : PhysicalChartParameter → SourceCriticalHistory)
    (σ : PhysicalChartParameter → ℂ) (gradient : PhysicalChartParameter → ℂ × ℂ)
    (hreal : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      SourceCriticalHistoryReal (physical y) ∧ SourceCriticalHistoryReal (tuned y))
    (hphysical : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      criticalPlusQuadratic ((physical y).q 0) = y + matchedBulkFlowCorrection s₀ (σ y) (gradient y))
    (hq : ContinuousOn (fun y => criticalPlusQuadratic ((tuned y).q 0))
      {y | physicalChartParameterNorm y ≤ b * s₀})
    (hσ : ContinuousOn σ {y | physicalChartParameterNorm y ≤ b * s₀})
    (hg : ContinuousOn gradient {y | physicalChartParameterNorm y ≤ b * s₀})
    (hqsize : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      ‖criticalPlusQuadratic ((tuned y).q 0)‖ ≤ C * d)
    (hinput : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      s₀⁻¹ * ‖σ y‖ + ‖gradient y‖ ≤ d) :
    ∃ y, physicalChartParameterNorm y ≤ M * d ∧ (physical y).q 0 = (tuned y).q 0 := by
  let Φ := fun y => criticalPlusQuadratic ((tuned y).q 0) -
    matchedBulkFlowCorrection s₀ (σ y) (gradient y)
  obtain ⟨hΦ, hsmall⟩ := matchedBulkFlow_matchingMap_of_continuousJets s₀ b C d
    (fun y => criticalPlusQuadratic ((tuned y).q 0)) σ gradient hs₀ hq hσ hg hqsize hinput
  obtain ⟨y, hy, hfixed⟩ := matchedBulkFlow_fixedPoint_of_brouwer hB Φ s₀ b
    (3 * (C + 1)) d M hd hM (mul_nonneg hMpos hd) hchart hΦ hsmall
  have hinside := hy.trans hchart.le
  obtain ⟨hpr, htr⟩ := hreal y hinside
  exact ⟨y, hy, matchedBulkFlow_initialQuadratic_of_fixedPoint
    (physical y) (tuned y) hpr htr s₀ (σ y) (gradient y) y (hphysical y hinside) hfixed⟩

/-!
## `MatchedBulkFlowChartBrouwer`

```lean
@[expose] noncomputable def MatchedBulkFlowChartBrouwer : Prop :=
  ∀ (r : ℝ) (Φ : PhysicalChartParameter → PhysicalChartParameter),
    0 < r →
    ContinuousOn Φ {y | physicalChartParameterNorm y ≤ r} →
    Set.MapsTo Φ {y | physicalChartParameterNorm y ≤ r} {y | physicalChartParameterNorm y ≤ r} →
    ∃ y, physicalChartParameterNorm y ≤ r ∧ Φ y = y
```

* the proof of Theorem 5.29 [`thm:matched-bulk-flow`] uses the closed smaller ball in the real chart of three
  complex coordinates. The radius is `r` and the ambient chart is
  `PhysicalChartParameter`.
* Continuity and the self-map property appear as `ContinuousOn` and
  `Set.MapsTo` after the radius and map quantifiers.
* The fixed point lies in the same ball and obeys `Φ y = y`.
* The separate zero-radius case follows in the helper from its size bound.
  The positive-radius case follows from the Brouwer input.
-/

end TiltedIsing.Impl.RG
