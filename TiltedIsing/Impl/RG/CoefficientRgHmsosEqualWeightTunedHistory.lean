-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMemberCertification
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalFixedPoint
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightCriticalInput
import Mathlib.Tactic

/-! # A temperature-dependent contraction ball on the physical chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped ComplexConjugate

/-- If the two-history bound holds at radii proportional to the
temperature amplitude, its size and Lipschitz clauses suffice to
choose a ball of that order. The cutoff ceiling depends on the
two-history constant. The proportionality factor can be chosen after
the endpoint and quartic bounds but before temperature
(the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem coefficientRgHistoryRadius_of_endpointRate {C : ℝ} (hC : 0 < C) :
    ∃ c η : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < η ∧
      ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ B : ℝ, 0 < B ∧ R ≤ B ∧
        ∀ d s t : ℝ, 0 < d → B * d ≤ η → 0 ≤ s → s ≤ η → |t| ≤ T * d →
          let e := B * d
          let r := c * e
          0 < e ∧ 0 ≤ r ∧ r ≤ e ∧
          |t| + criticalFlowHistoryDecayConstant * r ≤ e ∧
          criticalTailConstant * (C * (R * d + e * (r + s) + e ^ 2)) ≤ r / 2 ∧
          criticalTailConstant * (C * (e + s + R * d / e)) ≤ 1 / 2 := by
  have hD : 0 ≤ criticalFlowHistoryDecayConstant :=
    inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  have hK : 0 < criticalTailConstant :=
    zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  let c := 1 / (8 * (1 + criticalFlowHistoryDecayConstant))
  let η := c / (8 * (criticalTailConstant * C))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcD : (1 + criticalFlowHistoryDecayConstant) * c = 1 / 8 := by
    dsimp only [c]
    field_simp
  have hc₁ : c ≤ 1 := by
    nlinarith only [hcD, mul_nonneg hD hc.le]
  have hη : 0 < η := by dsimp [η]; positivity
  have hηK : (criticalTailConstant * C) * η = c / 8 := by
    dsimp only [η]
    field_simp
  refine ⟨c, η, hc, hc₁, hη, fun R T _ _ => ?_⟩
  let B := max (max 1 R) (max (T / c) (R / η))
  have hB : 0 < B := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hTB : T ≤ c * B := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_left _ _).trans (le_max_right _ _))
  have hRB : R ≤ η * B := by
    rw [mul_comm]
    exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B, hB, (le_max_right _ _).trans (le_max_left _ _), fun d s t hd heη _ hsη ht => ?_⟩
  dsimp only
  let e := B * d
  let r := c * e
  change 0 < e ∧ 0 ≤ r ∧ r ≤ e ∧
    |t| + criticalFlowHistoryDecayConstant * r ≤ e ∧
    criticalTailConstant * (C * (R * d + e * (r + s) + e ^ 2)) ≤ r / 2 ∧
    criticalTailConstant * (C * (e + s + R * d / e)) ≤ 1 / 2
  have he : 0 < e := mul_pos hB hd
  have hr : 0 ≤ r := mul_nonneg hc.le he.le
  have hre : r ≤ e := mul_le_of_le_one_left he.le hc₁
  have htr : |t| ≤ r := ht.trans (by
    simpa only [r, e, mul_assoc] using mul_le_mul_of_nonneg_right hTB hd.le)
  have hδ : R * d ≤ η * e := by
    simpa only [e, mul_assoc] using mul_le_mul_of_nonneg_right hRB hd.le
  have hrη : r ≤ η := hre.trans heη
  have hδe : R * d / e ≤ η := (div_le_iff₀ he).mpr hδ
  refine ⟨he, hr, hre, ?_, ?_, ?_⟩
  · calc
      _ ≤ r + criticalFlowHistoryDecayConstant * r := add_le_add_left htr _
      _ = ((1 + criticalFlowHistoryDecayConstant) * c) * e := by dsimp [r]; ring
      _ ≤ e := by rw [hcD]; exact mul_le_of_le_one_left he.le (by norm_num)
  · have hsize : R * d + e * (r + s) + e ^ 2 ≤ (4 * η) * e := by
      nlinarith only [hδ, mul_le_mul_of_nonneg_left (add_le_add hrη hsη) he.le,
        mul_le_mul_of_nonneg_left heη he.le]
    calc
      _ ≤ (criticalTailConstant * C) * ((4 * η) * e) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hsize (mul_nonneg hK.le hC.le)
      _ = r / 2 := by dsimp only [r]; linear_combination 4 * e * hηK
  · have hlip : e + s + R * d / e ≤ 3 * η := by linarith only [heη, hsη, hδe]
    calc
      _ ≤ (criticalTailConstant * C) * (3 * η) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hlip (mul_nonneg hK.le hC.le)
      _ = 3 * (c / 8) := by linear_combination 3 * hηK
      _ ≤ 1 / 2 := by linarith only [hc₁]

/-- A two-history estimate at the temperature-dependent radius gives a
real tuned history and a linear bound on its weighted coordinates.
The endpoint is the signed moving first integration, which the sampled
recursion trims. The size bound comes from the radius of the contraction ball
(Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgHmsosTunedCoordinates_of_twoHistoryAtRate {C : ℝ} (hC : 0 < C) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
      ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ B : ℝ, 0 < B ∧ R ≤ B ∧
      ∀ {s b d : ℝ}
        (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
        (U : ∀ y, JetKernel (D y).shell.p),
        0 < d → B * d ≤ η →
        (∀ y, (D y).shell.dStar.val = s) → s / 2 ≤ η →
        (∀ y, (U y).PhysicalReal) →
        (∀ y, |((U y).localReadout (s / 2)).quartic.re| ≤ T * d) →
        (∀ y,
          SourceCausalCriticalTwoHistory (D y) (U y)
            (B * d) (c * (B * d)) (R * d) C) →
        ∃ x : DressedSourceParameter s b → SourceCriticalCoordinates, ∀ y,
          let t := ((U y).localReadout (s / 2)).quartic.re
          let F := sourceSampledCausalCriticalBeta (D y) (U y)
          ‖x y‖ ≤ c * (B * d) ∧
          SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t (x y)) ∧
          SourceCriticalForwardStep F (sourceCriticalHistoryOfCoordinates t (x y)) ∧
          (∀ z : SourceCriticalCoordinates, ‖z‖ ≤ c * (B * d) →
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t z) →
            SourceCriticalForwardStep F (sourceCriticalHistoryOfCoordinates t z) → z = x y) ∧
          ‖criticalHistoryQuadratic (x y) 0‖ ≤ (c * B) * d := by
  obtain ⟨c, η, hc, _, hη, hbound⟩ := coefficientRgHistoryRadius_of_endpointRate hC
  refine ⟨c, η, hc, hη, fun R T hR hT => ?_⟩
  obtain ⟨B, hB, hRB, hnum⟩ := hbound R T hR hT
  refine ⟨B, hB, hRB, ?_⟩
  intro s b d D U hd heη hscale hsη hreal ht hest
  have hsolution (y) :
      ∃ x : SourceCriticalCoordinates,
        let t := ((U y).localReadout (s / 2)).quartic.re
        let F := sourceSampledCausalCriticalBeta (D y) (U y)
        ‖x‖ ≤ c * (B * d) ∧
        SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
        SourceCriticalForwardStep F (sourceCriticalHistoryOfCoordinates t x) ∧
        (∀ z : SourceCriticalCoordinates, ‖z‖ ≤ c * (B * d) →
          SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t z) →
          SourceCriticalForwardStep F (sourceCriticalHistoryOfCoordinates t z) → z = x) := by
    let Dh := criticalHalfCutoff (D y)
    have hhalf : infraredScale Dh.shell 0 = s / 2 := by
      rw [criticalHalfCutoff_scale, infraredScale_succ]
      simp [infraredScale, hscale y]
    have hs : 0 ≤ infraredScale Dh.shell 0 :=
      (div_pos Dh.shell.dStar.property (by positivity)).le
    obtain ⟨he, hr, hre, hquartic, hsize, hlip⟩ :=
      hnum d (infraredScale Dh.shell 0) _ hd heη hs (hhalf.le.trans hsη) (ht y)
    obtain ⟨x, hx, hxr, hstep, huniq, _⟩ := sourceCriticalFlow_existsUnique_of_twoHistory
      (D y) (U y) (hreal y) he hr hre hC
      (mul_nonneg hR hd.le) hquartic (hest y) hsize hlip
    exact ⟨x, hx, hxr, hstep, huniq⟩
  choose x hx using hsolution
  refine ⟨x, fun y => ?_⟩
  obtain ⟨hnorm, hxr, hstep, huniq⟩ := hx y
  refine ⟨hnorm, hxr, hstep, huniq, ?_⟩
  have hq := criticalHistoryQuadratic_le (x y) 0
  rw [pow_zero, one_mul] at hq
  exact hq.trans (by simpa only [mul_assoc] using hnorm)

end TiltedIsing.Impl.RG
