-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceCriterion
import Mathlib.Tactic

/-! # Quantitative reserved order caps from planar envelopes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped ENNReal Topology

/-- Select the numerical rooted planar activity bound and the free
endpoint cap before the temperature and chart. The supplied activities
include all endpoint size reserves used by the corresponding rows. -/
theorem vacuumTreeSplit_planarRootedActivity_eventually_of_packetOneEnvelopes
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K pressure G : ℝ) (hK : 0 ≤ K) (hp : 0 < pressure) (hG : 0 ≤ G) :
    ∃ d a : ℝ, 0 < d ∧ 0 < a ∧
      (4 * (ENNReal.ofReal G * ENNReal.ofReal d / ENNReal.ofReal (pressure/16)) : ℝ≥0∞) ≤ 1/4 ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange),
        ∀ A : TorusFirstTreesPlanarInput → ℝ≥0∞,
        (∀ p, A (.inl p) ≤ firstTreeInputPatternActivity (F.slice β) β K ξ pressure p) →
        (∀ e : VacuumPlanarFreeEdge, A (.inr e) ≤ ENNReal.ofReal a) →
        ∀ x : HexVertex, (∑' p : TorusFirstTreesPlanarInput, if x ∈ p.support then
          A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (pressure/16)) p.support
          else 0) ≤ ENNReal.ofReal d := by
  let v := pressure/16
  let d₀ := v / (64 * (G+1))
  let a := d₀ / (3 * Real.exp (2*v))
  have hv : 0 < v := by dsimp [v]; positivity
  have hd : 0 < d₀ := by dsimp [d₀]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hfree : 3 * (a * Real.exp (2*v)) = d₀ := by
    dsimp only [a]
    field_simp
  have hdEq : d₀ * (64 * (G+1)) = v :=
    div_mul_cancel₀ _ (by positivity)
  have hsmall : 4 * (G * (2*d₀) / v) ≤ 1/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).2
    nlinarith only [hdEq, hd, mul_nonneg hG hd.le]
  refine ⟨2*d₀,a,by positivity,ha,?_,?_⟩
  · have h := ENNReal.ofReal_le_ofReal hsmall
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG, ENNReal.ofReal_ofNat] at h
    simpa only [v, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h
  filter_upwards [firstTreeInputSupportActivity_small F.bulkDiagonal K pressure hp d₀ hd] with β hβ
  intro hb ξ hξ A hpatt hf x
  have hsup :
      (∑' S : {S : Finset HexVertex // x ∈ S},
        firstTreeInputSupportActivity (F.slice β) β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal d₀ := by
    refine le_trans ?_ (hβ (F.bulkDiagonal_mem_betaRange hb) ξ (F.mem_parameterRange_of_slice hξ) x)
    simp_rw [← firstTreeInputPatternActivity_pushforward]
    apply ENNReal.tsum_le_tsum
    intro S
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply firstSourceSupportActivity_mono
    intro P
    unfold firstTreeInputPatternActivity
    exact add_le_add (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hb hK P)
      (firstTreeFatPatternActivity_slice_eq_bulkDiagonal F β ξ pressure P).le
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat 2, two_mul]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  apply add_le_add
  · rw [← firstTreeInputPatternActivity_pushforward, firstTreeSupportActivity_rooted_sum] at hsup
    apply (ENNReal.tsum_le_tsum (fun p : RGPlanarPattern => ?_)).trans hsup
    by_cases he : x ∈ rgPlanarPatternSupportFinset p
    · rw [if_pos (show x ∈ TorusFirstTreesPlanarInput.support (.inl p) from he), if_pos he]
      exact mul_le_mul_of_nonneg_right (hpatt p) bot_le
    · rw [if_neg (show x ∉ TorusFirstTreesPlanarInput.support (.inl p) from he), if_neg he]
  · refine (le_of_eq ?_).trans ((vacuumPlanar_free_rootedActivity_le v hv.le A _ hf x).trans_eq ?_)
    · apply tsum_congr
      intro e
      by_cases he : x ∈ TorusFirstTreesPlanarInput.support (.inr e) <;> simp [he,v]
    · rw [← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), hfree]

end TiltedIsing.Impl.RG.Packet3

