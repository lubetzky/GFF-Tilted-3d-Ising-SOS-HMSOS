-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformBareSymbolClearance
public import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import Mathlib.Tactic

/-! # Linear bare-symbol clearance at a shrinking physical cutoff -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- For one physical liquid weight, a distance (b s) from both bare
zeros gives a modulus at least (m s). The constant (m) is fixed
before the shrinking scale. Combine the bare simple-zero estimates
with compact clearance away from both fixed zero neighborhoods
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgKasteleynSymbol_scaledClearance
    (w : LiquidHoneycombWeights) {b : ℝ} (hb : 0 < b) :
    ∃ m : ℝ, 0 < m ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ k ∈ momentumSquare,
        b * s ≤ momentumNorm (k - liquidRootPlus w) →
        b * s ≤ momentumNorm (k - liquidRootMinus w) →
        m * s ≤ ‖kasteleynSymbol w k‖ := by
  let W : CoefficientRgCompactLiquidWeightSet :=
    ⟨{w}, by rw [Set.image_singleton]; exact isCompact_singleton⟩
  let F := kasteleynDressedDispersionSourceData w
  let G := dressedSourceBareLocalBounds F
  let r := G.radius
  have hr : 0 < r := G.radius_pos
  have hD : (dressedDispersionSourceData_bareShellData F).D = kasteleynSymbol w :=
    funext (kasteleynBareDispersion_plane w)
  have hp : (dressedDispersionSourceData_bareShellData F).p 0 = liquidRootPlus w := by
    ext <;> simp [F, dressedDispersionSourceData_bareShellData,
      kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint,
      physicalPlaneToComplex, Complex.equivRealProd]
  have hq : (dressedDispersionSourceData_bareShellData F).p 1 = liquidRootMinus w := by
    ext <;> simp [F, dressedDispersionSourceData_bareShellData,
      kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint,
      physicalPlaneToComplex, Complex.equivRealProd]
  obtain ⟨M, hM, haway⟩ := coefficientRgKasteleynSymbol_boundedBelow_uniform W hr
  let m := min (G.lowerConstant * b) M
  refine ⟨m, lt_min (mul_pos G.lowerConstant_pos hb) hM, ?_⟩
  intro s hs hs₁ k hk hplus hminus
  have hlocal (f : Fin 2) (p : ℝ × ℝ)
      (he : (dressedDispersionSourceData_bareShellData F).p f = p)
      (hnear : momentumNorm (k - p) < r) (hstep : b * s ≤ momentumNorm (k - p)) :
      m * s ≤ ‖kasteleynSymbol w k‖ := by
    have hball : k - p ∈ Metric.ball (0 : ℝ × ℝ) G.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (momentumProductNorm_le _).trans_lt hnear
    have hlower := (G.lower f (k - p) hball).1
    rw [he, hD, show p + (k - p) = k by abel] at hlower
    calc
      m * s ≤ (G.lowerConstant * b) * s :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
      _ ≤ G.lowerConstant * momentumNorm (k - p) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hstep G.lowerConstant_pos.le
      _ ≤ _ := hlower
  by_cases hnear : momentumNorm (k - liquidRootPlus w) < r
  · exact hlocal 0 _ hp hnear hplus
  by_cases hnear' : momentumNorm (k - liquidRootMinus w) < r
  · exact hlocal 1 _ hq hnear' hminus
  exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans
    (mul_le_of_le_one_right hM.le hs₁)).trans
    (haway w (Set.mem_singleton _) k hk (le_of_not_gt hnear) (le_of_not_gt hnear'))

end TiltedIsing.Impl.RG
