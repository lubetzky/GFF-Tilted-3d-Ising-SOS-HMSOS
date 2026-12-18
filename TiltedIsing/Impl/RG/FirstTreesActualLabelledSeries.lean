-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportSeries
public import TiltedIsing.Impl.RG.FirstTreesFastDepthSeries
import Mathlib.Tactic

/-! # The entire actual labelled support series becomes small

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The fixed Fourier-kernel row norm can be arbitrarily
large. The actual admissible thin/fat input activities are chosen
small afterwards. All orders, every labelled spanning tree, and every
support assignment are included simultaneously in this theorem.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- For any fixed finite kernel row norm, the complete labelled support
series is small for the actual admissible input activities. -/
theorem firstTreeActualLabelledSupportSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 < G)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        firstTreeLabelledSupportSeries (firstTreeInputSupportActivity F β K ξ pressure)
          k root ≤ ENNReal.ofReal ε := by
  let u := pressure/16
  let δ := min (ε/2) (u/(8*(G+1)))
  have hu : 0 < u := by dsimp [u]; positivity
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₁ : 2*δ ≤ ε := by have := min_le_left (ε/2) (u/(8*(G+1))); dsimp [δ]; linarith
  have hδ₂ : 4*(G*δ/u) ≤ 1/2 := by
    have hden : 0 < 8*(G+1) := by positivity
    have hd' : δ*(8*(G+1)) ≤ u := (le_div_iff₀ hden).mp (min_le_right _ _)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith
  have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have he : ENNReal.ofReal (4*(G*δ/u)) =
        4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal u) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos hu,
        ENNReal.ofReal_mul hG.le]
      norm_num
    rw [← he]
    have ht : ENNReal.ofReal ((1 : ℝ)/2) = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    simpa only [ht] using ENNReal.ofReal_le_ofReal hδ₂
  filter_upwards [firstTreeInputSupportActivity_small F K pressure hP δ hδ] with β hb
  intro hβ ξ hξ root
  unfold firstTreeLabelledSupportSeries
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal δ*
        (4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal u))^r :=
      ENNReal.tsum_le_tsum (fun r => firstTreeLabelledSupportOrder_bound r _ _ u hu _ _
        hrow (hb hβ ξ hξ) root)
    _ ≤ ∑' r : ℕ, ENNReal.ofReal δ*((2 : ℝ≥0∞)⁻¹)^r :=
      ENNReal.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (a := 4*(ENNReal.ofReal G*ENNReal.ofReal δ/ENNReal.ofReal u))
        (b := (2 : ℝ≥0∞)⁻¹) (by positivity) hq r)
        (bot_le : 0 ≤ ENNReal.ofReal δ))
    _ = 2*ENNReal.ofReal δ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
    _ ≤ ENNReal.ofReal ε := by
      have h := ENNReal.ofReal_le_ofReal hδ₁
      simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using h

/-- The full labelled support-tree majorant, with the rooted cumulant
factorials, is arbitrarily small uniformly over anchors and admissible
parameters. The weighted actual fast kernel is fixed before beta. -/
theorem firstTreeFastActualLabelledSupportSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (D : FirstIntegrationCutoff) (hd : D.d.val < firstIntegrationBoundaryScale D.weights) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
        ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        firstTreeLabelledSupportSeries (firstTreeInputSupportActivity F β K ξ pressure)
          (firstTreeFastWeightedEdges D a) root ≤ ENNReal.ofReal ε := by
  obtain ⟨a,G,ha,hG,hrow⟩ := firstTreeFastWeightedEdges_finite D hd
  exact ⟨a,ha,fun ε hε => firstTreeActualLabelledSupportSeries_small F K pressure hP
    (firstTreeFastWeightedEdges D a) G hG hrow ε hε⟩

end TiltedIsing.Impl.RG
