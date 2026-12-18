-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceCriterion
import Mathlib.Tactic

/-! # Selection of the planar rooted reserves before the member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped ENNReal Topology

/-- One line cap and one pressure floor suffice to choose the free-edge
budget before temperature, the slice parameter, torus and twist. The
interaction part uses the anchored thin and fat counts. -/
theorem vacuumPlanar_rootedSeries_eventually_of_packetOneEnvelopes
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K pressure G : ℝ) (hK : 0 ≤ K) (hp : 0 < pressure) (hG : 0 ≤ G) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange),
      ∀ (A : TorusFirstTreesPlanarInput → ℝ≥0∞) (line : HexVertex → HexVertex → ℝ≥0∞),
        (∀ p, A (.inl p) * (1 + ((rgPlanarPatternEdges p).card : ℝ≥0∞)) ≤
          firstTreeInputPatternActivity (F.slice β) β K ξ pressure p) →
        (∀ e : VacuumPlanarFreeEdge, A (.inr e) * 2 ≤ ENNReal.ofReal a) →
        (∀ x, (∑' y, line x y) ≤ ENNReal.ofReal G) →
        ∀ x, firstTreePatternSeries TorusFirstTreesPlanarInput.support
          (fun p => A p * (1 + (p.edges.card : ℝ≥0∞))) line x ≠ ⊤ := by
  let v := pressure / 16
  let δ := v / (16 * (G+1))
  let a := δ / (3 * Real.exp (2*v))
  have hv : 0 < v := by dsimp [v]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hbudget : δ + 3 * (a * Real.exp (2*v)) = 2*δ := by
    have hexp := (Real.exp_pos (2*v)).ne'
    dsimp only [a]
    field_simp
    <;> ring
  have hsmall : 4 * (G * (δ + 3 * (a * Real.exp (2*v))) / v) < 1 := by
    rw [hbudget]
    have hd : δ * (16*(G+1)) = v := by
      dsimp only [δ]
      exact div_mul_cancel₀ _ (by positivity : 16*(G+1) ≠ 0)
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hv).mpr
    nlinarith
  have hsmall' : (4 : ℝ≥0∞) * (ENNReal.ofReal G *
      (ENNReal.ofReal δ + 3 * (ENNReal.ofReal a * ENNReal.ofReal (Real.exp (2*v)))) /
        ENNReal.ofReal v) < 1 := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hsmall
    simp only [ENNReal.ofReal_one, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG, ENNReal.ofReal_add hδ.le
        (by positivity : 0 ≤ 3 * (a * Real.exp (2*v))),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_mul ha.le,
      ENNReal.ofReal_ofNat] at hh
    exact hh
  refine ⟨a, ha, ?_⟩
  filter_upwards [firstTreeInputSupportActivity_small F.bulkDiagonal K pressure hp δ hδ] with β hβ
  intro hb ξ hξ A line hpatt hf hl x
  have hsup (z : HexVertex) :
      (∑' S : {S : Finset HexVertex // z ∈ S},
        firstTreeInputSupportActivity (F.slice β) β K ξ pressure S.val *
          TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S.val) ≤ ENNReal.ofReal δ := by
    refine le_trans ?_ (hβ (F.bulkDiagonal_mem_betaRange hb) ξ (F.mem_parameterRange_of_slice hξ) z)
    simp_rw [← firstTreeInputPatternActivity_pushforward]
    apply ENNReal.tsum_le_tsum
    intro S
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply firstSourceSupportActivity_mono
    intro P
    unfold firstTreeInputPatternActivity
    exact add_le_add (firstTreeThinPatternActivity_slice_le_bulkDiagonal F hb hK P)
      (firstTreeFatPatternActivity_slice_eq_bulkDiagonal F β ξ pressure P).le
  exact vacuumPlanar_rootedSeries_ne_top_of_packetOneBudgets (F.slice β) β K ξ pressure hp A line
    (ENNReal.ofReal G) (ENNReal.ofReal δ) (ENNReal.ofReal a) ENNReal.ofReal_ne_top hl hpatt hf
    hsup hsmall' ENNReal.ofReal_ne_top x

end TiltedIsing.Impl.RG.Packet3

