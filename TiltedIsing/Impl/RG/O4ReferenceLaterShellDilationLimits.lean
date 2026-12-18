-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLaterShellPinnedDilation
import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.Tactic

/-! # Signed cutoff limits under the next shell's change of units -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG

/-- Changing spatial units and multiplying by a fixed coefficient
preserve signed total variation convergence. This applies to the
engineering dilation and the additional length factor of a marked source. -/
theorem o4Coefficient_scaledMap_tendsto_of_totalVariation
    {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (l : Filter ι)
    (μ : ι → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ)
    (p : X → Y) (hp : Measurable p) (c : ℂ)
    (hμ : Tendsto (fun i => (μ i).etvDist ν) l (𝓝 0)) :
    Tendsto (fun i => (c • (μ i).map p).etvDist (c • ν.map p)) l (𝓝 0) := by
  have hC := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) hμ (Or.inr enorm_ne_top)
  rw [mul_zero] at hC
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC (fun _ => bot_le)
  intro i
  change (c • (μ i).map p - c • ν.map p).variation Set.univ ≤
    ‖c‖ₑ * (μ i-ν).variation Set.univ
  have hMap := map_sub (VectorMeasure.mapGm (M := ℂ) p) (μ i) ν
  change (μ i-ν).map p = (μ i).map p - ν.map p at hMap
  rw [← smul_sub,← hMap,VectorMeasure.variation_smul,
    Measure.smul_apply,Measure.nnreal_smul_coe_apply,enorm_eq_nnnorm]
  apply mul_le_mul' le_rfl
  refine (VectorMeasure.variation_map_le (μ := μ i-ν) (φ := p) Set.univ).trans_eq ?_
  rw [Measure.map_apply hp MeasurableSet.univ,Set.preimage_univ]

/-- The actual engineering dilation preserves both period and UV
limits before the new field factor and the signed kinetic slot enter. -/
theorem o4PinnedCoefficient_dilate_cutoffLimits
    {n q : ℕ}
    (F : ℕ → ℝ → VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ)
    (P : ℕ → VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ)
    (Q : VectorMeasure ((Fin (n+n) ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hP : ∀ N, Tendsto (fun L => (F N L).etvDist (P N)) atTop (𝓝 0))
    (hQ : Tendsto (fun N => (P N).etvDist Q) atTop (𝓝 0)) :
    (∀ N, Tendsto (fun L => (o4PinnedCoefficient_dilate (F N L)).etvDist
      (o4PinnedCoefficient_dilate (P N))) atTop (𝓝 0)) ∧
    Tendsto (fun N => (o4PinnedCoefficient_dilate (P N)).etvDist
      (o4PinnedCoefficient_dilate Q)) atTop (𝓝 0) := by
  let X := (Fin (n+n) ⊕ Fin q) → ℝ × ℝ
  let p (x : X) (i : Fin (n+n) ⊕ Fin q) := (1/2 : ℝ) • x i
  let c := ((4*(1/2 : ℝ)^n : ℝ) : ℂ)
  have hp : Measurable p := Measurable.of_eval fun i => (measurable_pi_apply i).const_smul (1/2 : ℝ)
  have he (μ : VectorMeasure X ℂ) : o4PinnedCoefficient_dilate μ = c • μ.map p := by
    ext u
    simp only [o4PinnedCoefficient_dilate,c,p,VectorMeasure.smul_apply,Complex.real_smul]
    rfl
  simp_rw [he]
  exact ⟨fun N => o4Coefficient_scaledMap_tendsto_of_totalVariation atTop (F N) (P N) p hp c (hP N),
    o4Coefficient_scaledMap_tendsto_of_totalVariation atTop P Q p hp c hQ⟩

end TiltedIsing.Impl.RG
