-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsTuning
import TiltedIsing.Impl.Transfer.FreeWeightsLiquid
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! # Compact liquid log-weight neighborhoods for the HMSOS reduction
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Set Topology Transfer

/-- The strict triangle inequalities in the pressure gauge (a=1)
(Lemma 5.43 [`lem:pressure-equal-density`]). -/
@[expose] def coefficientRgLiquidLogDomain : Set (ℝ × ℝ) :=
  {u | 1 < Real.exp u.1 + Real.exp u.2 ∧
    Real.exp u.1 < 1 + Real.exp u.2 ∧ Real.exp u.2 < 1 + Real.exp u.1}

/-- Strict liquid triangle inequalities give an open pressure domain. -/
theorem isOpen_coefficientRgLiquidLogDomain :
    IsOpen coefficientRgLiquidLogDomain := by
  have hx := Real.continuous_exp.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have hy := Real.continuous_exp.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  exact (isOpen_lt continuous_const (hx.add hy)).inter
    ((isOpen_lt hx (continuous_const.add hy)).inter (isOpen_lt hy (continuous_const.add hx)))

/-- In the liquid domain, max normalization recovers the liquid weight
representative from the pressure coordinates (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRg_exists_weights_of_mem_liquidLogDomain
    (u : ℝ × ℝ) (hu : u ∈ coefficientRgLiquidLogDomain) :
    ∃ w : LiquidHoneycombWeights, coefficientRgLogLiquidCoordinates w = u := by
  obtain ⟨ha, hb, hc⟩ := hu
  let b := Real.exp u.1
  let c := Real.exp u.2
  let m := max (1 : ℝ) (max b c)
  have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
  let w : LiquidHoneycombWeights :=
    { a := 1 / m
      b := b / m
      c := c / m
      a_pos := div_pos zero_lt_one hm
      b_pos := div_pos (Real.exp_pos _) hm
      c_pos := div_pos (Real.exp_pos _) hm
      a_lt := by rw [← add_div]; exact div_lt_div_of_pos_right ha hm
      b_lt := by rw [← add_div]; exact div_lt_div_of_pos_right hb hm
      c_lt := by rw [← add_div]; exact div_lt_div_of_pos_right hc hm
      max_eq_one := by
        rw [max_div_div_right hm.le b c, max_div_div_right hm.le 1 (max b c)]
        exact div_self hm.ne' }
  refine ⟨w, Prod.ext ?_ ?_⟩
  · change Real.log ((b / m) / (1 / m)) = u.1
    rw [div_div_div_cancel_right₀ hm.ne', div_one]
    exact Real.log_exp _
  · change Real.log ((c / m) / (1 / m)) = u.2
    rw [div_div_div_cancel_right₀ hm.ne', div_one]
    exact Real.log_exp _

/-- The common normalization cancels from the free log ratios in the
pressure chart. The denominator is the positive sine weight of the
orientation carrying `a` (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgOrientedFreeWeights_logCoordinates
    (ρ : OpenDensitySimplex) :
    coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ) =
      (Real.log (densitySineWeight ρ 1 / densitySineWeight ρ 2),
        Real.log (densitySineWeight ρ 0 / densitySineWeight ρ 2)) := by
  change (Real.log (coefficientRgLiquidEdgeWeight _ 1 / coefficientRgLiquidEdgeWeight _ 2),
    Real.log (coefficientRgLiquidEdgeWeight _ 0 / coefficientRgLiquidEdgeWeight _ 2)) = _
  simp only [coefficientRgOrientedFreeWeights_edge, densitySineWeight]
  rw [div_div_div_cancel_right₀ (densitySineMaximum_pos (openDensitySimplexReverse ρ)).ne',
    div_div_div_cancel_right₀ (densitySineMaximum_pos (openDensitySimplexReverse ρ)).ne']

/-- Free pressure coordinates vary continuously with the prescribed density
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem continuous_coefficientRgFreeLogWeights :
    Continuous (fun ρ : OpenDensitySimplex =>
      coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)) := by
  have hs (i : Fin 3) : Continuous (fun ρ : OpenDensitySimplex => densitySineWeight ρ i) :=
    Real.continuous_sin.comp (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  simp only [coefficientRgOrientedFreeWeights_logCoordinates]
  have h (i : Fin 3) := (hs i).div (hs 2) (fun ρ => (densitySineWeight_pos ρ 2).ne')
  exact ((h 1).log (fun ρ => (div_pos (densitySineWeight_pos ρ 1)
      (densitySineWeight_pos ρ 2)).ne')).prodMk
      ((h 0).log (fun ρ => (div_pos (densitySineWeight_pos ρ 0)
        (densitySineWeight_pos ρ 2)).ne'))

/-- Compact liquid log coordinates give one compact weight set in the
max-normalized gauge. All chart weights with these coordinates belong
to it, so the same set may be used in compact-uniform canonical and
matched-flow estimates (§5.5.2 [`sec:finite-volume-sources`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCompactLiquidWeightSet_of_logChart
    (U : Set (ℝ × ℝ)) (hU : IsCompact U) (hliquid : U ⊆ coefficientRgLiquidLogDomain) :
    ∃ W : CoefficientRgCompactLiquidWeightSet,
      ∀ w : LiquidHoneycombWeights, w ∈ W.weights ↔ coefficientRgLogLiquidCoordinates w ∈ U := by
  let weights := coefficientRgLogLiquidCoordinates ⁻¹' U
  let B (u : ℝ × ℝ) := Real.exp u.1
  let C (u : ℝ × ℝ) := Real.exp u.2
  let M (u : ℝ × ℝ) := max 1 (max (B u) (C u))
  let Φ (u : ℝ × ℝ) (i : Fin 3) :=
    if i = 0 then 1 / M u else if i = 1 then B u / M u else C u / M u
  have hB : Continuous B := Real.continuous_exp.comp continuous_fst
  have hC : Continuous C := Real.continuous_exp.comp continuous_snd
  have hM : Continuous M := continuous_const.max (hB.max hC)
  have hm (u : ℝ × ℝ) : M u ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  have hΦ : Continuous Φ := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const.div hM hm
    · exact hB.div hM hm
    · exact hC.div hM hm
  have hcoord (w : LiquidHoneycombWeights) :
      coefficientRgLiquidWeightCoordinates w = Φ (coefficientRgLogLiquidCoordinates w) := by
    let u := coefficientRgLogLiquidCoordinates w
    have hBu : B u = w.b / w.a := Real.exp_log (div_pos w.b_pos w.a_pos)
    have hCu : C u = w.c / w.a := Real.exp_log (div_pos w.c_pos w.a_pos)
    have hMu : M u = 1 / w.a := by
      unfold M
      rw [hBu, hCu, ← div_self w.a_pos.ne', max_div_div_right w.a_pos.le,
        max_div_div_right w.a_pos.le, w.max_eq_one, div_self w.a_pos.ne']
    funext i
    change coefficientRgLiquidWeightCoordinates w i = Φ u i
    fin_cases i <;> simp [coefficientRgLiquidWeightCoordinates, Φ, hBu, hCu, hMu, w.a_pos.ne']
  have himage : coefficientRgLiquidWeightCoordinates '' weights = Φ '' U := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨coefficientRgLogLiquidCoordinates w, hw, (hcoord w).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨w, hw⟩ := coefficientRg_exists_weights_of_mem_liquidLogDomain u (hliquid hu)
      exact ⟨w, show coefficientRgLogLiquidCoordinates w ∈ U from hw.symm ▸ hu,
        (hcoord w).trans (congrArg Φ hw)⟩
  exact ⟨⟨weights, himage.symm ▸ hU.image hΦ⟩, fun _ => Iff.rfl⟩

/-- A common compact weight set contains all sufficiently close liquid weights
around the free coordinates of a compact positive slope set (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCompactLiquidWeightSet_and_chart_near_slopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ r : ℝ, 0 < r ∧
      ∀ (θ : K),
        (∀ w : LiquidHoneycombWeights, ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
            (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property)))‖ ≤ r →
        w ∈ W.weights) ∧
          Metric.closedBall (coefficientRgLogLiquidCoordinates
            (coefficientRgOrientedFreeWeights
              (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property)))) r ⊆
            coefficientRgLogLiquidCoordinates '' W.weights := by
  let ρ (θ : K) := coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property)
  have hρ : Continuous ρ := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have h₁ : Continuous (fun θ : K => θ.val.1) := continuous_fst.comp continuous_subtype_val
    have h₂ : Continuous (fun θ : K => θ.val.2) := continuous_snd.comp continuous_subtype_val
    have hd : Continuous (fun θ : K => 1 + θ.val.1 + θ.val.2) :=
      (continuous_const.add h₁).add h₂
    have hn (θ : K) : 1 + θ.val.1 + θ.val.2 ≠ 0 :=
      ne_of_gt (by linarith [(hK.2 _ θ.property).1, (hK.2 _ θ.property).2])
    fin_cases i
    · exact h₁.div hd hn
    · exact h₂.div hd hn
    · exact continuous_const.div hd hn
  let f (θ : K) := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights (ρ θ))
  have hf : Continuous f := continuous_coefficientRgFreeLogWeights.comp hρ
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.1
  let C := range f
  have hC : IsCompact C := isCompact_range hf
  have hsub : C ⊆ coefficientRgLiquidLogDomain := by
    rintro _ ⟨θ, rfl⟩
    let w := coefficientRgOrientedFreeWeights (ρ θ)
    change 1 < Real.exp (Real.log (w.b / w.a)) + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.b / w.a)) < 1 + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.c / w.a)) < 1 + Real.exp (Real.log (w.b / w.a))
    rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos),
      ← add_div, ← div_self w.a_pos.ne', ← add_div, ← add_div]
    exact ⟨div_lt_div_of_pos_right w.a_lt w.a_pos, div_lt_div_of_pos_right w.b_lt w.a_pos,
      div_lt_div_of_pos_right w.c_lt w.a_pos⟩
  obtain ⟨r, hr, hsub⟩ := hC.exists_cthickening_subset_open isOpen_coefficientRgLiquidLogDomain hsub
  obtain ⟨W, hW⟩ := coefficientRgCompactLiquidWeightSet_of_logChart
    (Metric.cthickening r C) (Metric.isCompact_of_isClosed_isBounded
      Metric.isClosed_cthickening hC.isBounded.cthickening) hsub
  refine ⟨W, r, hr, fun θ => ⟨?_, ?_⟩⟩
  · intro w hw
    exact (hW w).mpr (Metric.closedBall_subset_cthickening (mem_range_self θ) r (by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hw))
  · intro u hu
    have hcenter : f θ ∈ C := mem_range_self θ
    have hu' := Metric.closedBall_subset_cthickening hcenter r
      (show u ∈ Metric.closedBall (f θ) r from hu)
    obtain ⟨w, hw⟩ := coefficientRg_exists_weights_of_mem_liquidLogDomain u (hsub hu')
    exact ⟨w, (hW w).mpr (hw.symm ▸ hu'), hw⟩

/-- A common compact weight set contains all sufficiently close liquid weights
around the free coordinates of a compact positive slope set (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCompactLiquidWeightSet_near_slopes
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ W : CoefficientRgCompactLiquidWeightSet, ∃ r : ℝ, 0 < r ∧
      ∀ (θ : K) (w : LiquidHoneycombWeights),
        ‖coefficientRgLogLiquidCoordinates w -
          coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
            (coefficientRgOpenDensityOfSlopes θ.val.1 θ.val.2 (hK.2 _ θ.property)))‖ ≤ r →
        w ∈ W.weights := by
  obtain ⟨W, r, hr, hW⟩ := coefficientRgCompactLiquidWeightSet_and_chart_near_slopes K hK
  exact ⟨W, r, hr, fun θ => (hW θ).1⟩

end TiltedIsing.Impl.RG

end
