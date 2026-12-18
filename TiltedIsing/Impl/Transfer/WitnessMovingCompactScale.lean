-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
public import TiltedIsing.Impl.RG.TorusFirstStepCutoffNonvacuity
import TiltedIsing.Impl.RG.FirstStepFamilyScale
import Mathlib.Tactic

/-! # Compact liquid weights and a prescribed common moving radius -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The compact normalized weight carrier maps into the coordinate carrier of
the uniform Kasteleyn estimates. -/
theorem witnessNormalizedLiquidWeight_coordinates_compact
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    IsCompact ((fun w : NormalizedLiquidWeight => fun i : Fin 3 =>
      if i = 0 then w.toLiquidHoneycombWeights.a else
      if i = 1 then w.toLiquidHoneycombWeights.b else w.toLiquidHoneycombWeights.c) '' K) := by
  apply hK.image
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> change Continuous (fun w : NormalizedLiquidWeight => _) <;> fun_prop

private theorem witnessMoving_angle₁_continuous :
    Continuous (fun w : NormalizedLiquidWeight => liquidRootAngle₁ w.toLiquidHoneycombWeights) := by
  change Continuous normalizedLiquidAngle₁
  unfold normalizedLiquidAngle₁
  apply Real.continuous_arccos.comp
  exact Continuous.div₀ (by fun_prop) (by fun_prop) fun w =>
    mul_ne_zero (mul_ne_zero (by norm_num) w.property.1.ne') w.property.2.1.ne'

private theorem witnessMoving_angle₁_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    ∃ a > 0, ∀ w ∈ K, a ≤ liquidRootAngle₁ w.toLiquidHoneycombWeights := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne witnessMoving_angle₁_continuous.continuousOn
  exact ⟨_, (liquidRootAngles_mem_Ioo w.toLiquidHoneycombWeights).1.1, fun _ hv => hmin hv⟩

/-- Once the uniform pressure and exterior constants and the moving-class
threshold are fixed, one positive outer scale pays the fat-chart margin and
gives exactly the prescribed radius for all weights. The boundary cap here
is the one in the moving class at that radius. -/
theorem witnessMovingCompact_commonScale
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (ε A p M c : ℝ) (hε : 0 < ε) (hA : 0 < A) (hp : 0 < p) :
    ∃ s : {s : ℝ // 0 < s}, s.val ≤ ε ∧
      c * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt (A * s.val) ≤ p / 32 ∧
      ∀ (hboundary : ∀ w : K, A * s.val ≤
        firstIntegrationBoundaryScale w.val.toLiquidHoneycombWeights / 4),
      ∃ cut : K → TorusFirstStepCutoff, ∀ w : K,
        (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
        (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = A * s.val := by
  obtain ⟨a, ha, hang⟩ := witnessMoving_angle₁_uniform K hK
  let cost := c * Real.exp 1 * (3 * Real.exp 1 * M)
  let margin := firstStepFamilyMarginScale p cost
  have hm : 0 < margin := firstStepFamilyMarginScale_pos hp
  let bound := min (a / 4) (min (1 / 2) margin)
  have hb : 0 < bound := lt_min (by positivity) (lt_min (by norm_num) hm)
  let s := min ε (bound / A)
  have hs : 0 < s := lt_min hε (div_pos hb hA)
  have hd : 0 < A * s := mul_pos hA hs
  have hcap : A * s ≤ bound := by
    calc
      A * s ≤ A * (bound / A) := mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le
      _ = bound := by field_simp
  have hsAngle : A * s ≤ a / 4 := hcap.trans (min_le_left _ _)
  have hsHalf : A * s ≤ 1 / 2 := hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsMargin : A * s ≤ margin := hcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨s, hs⟩, min_le_left _ _, (firstStepFamilyMarginScale_spec hp hd.le hsMargin le_rfl).2, ?_⟩
  intro hboundary
  let cut (w : K) : TorusFirstStepCutoff := by
    let v := w.val.toLiquidHoneycombWeights
    have hangle : A * s ≤ liquidRootAngle₁ v / 4 := by
      linarith [hang w.val w.property]
    have hbpos := firstIntegrationBoundaryScale_pos v
    have hbnd := hboundary w
    change A * s ≤ firstIntegrationBoundaryScale v / 4 at hbnd
    exact ⟨firstParametersCutoff v (A * s) hd hangle, firstParametersProfile,
      firstParametersCutoff_usesProfile v (A * s) hd hangle, by
        change A * s < firstIntegrationBoundaryScale v
        linarith, by
        change 2 * (A * s) < firstIntegrationBoundaryScale v
        linarith, hsHalf⟩
  exact ⟨cut, fun _ => ⟨rfl, rfl, rfl⟩⟩

end TiltedIsing.Impl.Transfer
