-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchSelection
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
public import TiltedIsing.Impl.RG.FirstStepFamilyData

import Mathlib.Tactic

/-! # First-integration torus charts with common volume thresholds -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers

/-- The physical fat inputs admit entropy charts, with thresholds for temperature and
torus size shared by all liquid weights and determinants valid for every normalized
unitary twist (the proof of Theorem 5.15 [`thm:torus-first-step`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgTorusFatCharts_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ β : ℝ in atTop, let D := family.slice β
      ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
      ∀ (w : LiquidHoneycombWeights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ P : RGTorusPattern T, C.torusFatPart T hT P ≠ 0 →
          ∃ chart : TorusFirstTreesInputChart P,
            (Fintype.card chart.selected.Residual : ℝ) ≤ η * P.1.card ∧
            (Fintype.card chart.selected.dual.Residual : ℝ) ≤ η * P.1.card ∧
            ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
              Real.exp ((freeDimerPressure w - η) * P.1.card) ≤
                ‖(chart.patchMatrix w y).det‖ := by
  let H := max 1 family.shapeConstant
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨ε₀, R₀, hpatch⟩ :=
    torusEntropyPatchesNode_uniformWeights_of_shape H hH hexistence hparity η hη
  have heps : ∀ᶠ β in atTop, (family.slice β).epsilon β < ε₀.val :=
    (tendsto_order.1 family.epsilon_tendsto_zero).2 _ ε₀.property
  have hrad : ∀ᶠ β in atTop, 2 * R₀.val ≤ (family.slice β).fatRadius β :=
    (tendsto_atTop.1 family.fatRadius_tendsto_top) _
  filter_upwards [heps, hrad] with β heps hrad
  intro D hβ
  obtain ⟨N₀, hpatch⟩ := hpatch
    ⟨D.epsilon β, D.epsilon_pos β hβ⟩
    ⟨D.fatRadius β / 2, div_pos (D.fatRadius_pos β hβ) (by norm_num)⟩
    heps.le (by dsimp; linarith)
  refine ⟨N₀, ?_⟩
  intro w ξ hξ C T hT hN P hP
  have hshape := ((D.bounded_shape T hT).trans (family.shapeConstant_bound β hβ)).trans
    (le_max_right 1 family.shapeConstant)
  obtain ⟨a, b, n, t, S, ST, hn, hblack, hwhite, hST, hchart, hres, hdual, hgain⟩ :=
    hpatch w T hshape hN P (C.torus_fat_shape T hT P hP)
  refine ⟨⟨a, b, n, t, S, hn, hblack, hwhite, hchart⟩, hres, hdual, ?_⟩
  intro y hy₀ hy₁ hy₂
  simpa only [TorusFirstTreesInputChart.patchMatrix, hST] using (hgain y hy₀ hy₁ hy₂).1

/-- A shared row and exterior exponent leave a common spatial reserve for the
finite torus rooted source estimate at a positive common pressure lower bound. -/
theorem coefficientRgMovingTorusSpatialReserve_of_pressure
    (C : FirstStepFamilyConstants) (P : ℝ) (hP : 0 < P) :
    ∃ s : ℝ, 0 < s ∧ 2 * s ≤ C.rowExponent ∧ 3 * s ≤ C.externalExponent ∧
      3 * s ≤ 1 ∧ 6 * s ≤ P / 16 := by
  let s := min (C.rowExponent / 2)
    (min (C.externalExponent / 3) (min (1 / 3) (P / 96)))
  have hsrow : s ≤ C.rowExponent / 2 := min_le_left _ _
  have hsext : s ≤ C.externalExponent / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hsone : s ≤ 1 / 3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsp : s ≤ P / 96 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨s, ?_, by linarith, by linarith, by linarith, by linarith⟩
  · exact lt_min (by linarith [C.rowExponent_pos])
      (lt_min (by linarith [C.externalExponent_pos]) (lt_min (by norm_num) (by positivity)))

end TiltedIsing.Impl.RG
