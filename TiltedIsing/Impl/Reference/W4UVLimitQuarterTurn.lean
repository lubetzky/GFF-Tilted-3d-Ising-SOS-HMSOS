-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UVOrderedQuarterTurn
import TiltedIsing.Impl.RG.O4ReferenceLaterShellDilationLimits
import Mathlib.Tactic

/-! # Total-variation closure of the canonical UV quarter-turn -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A total-variation limit of the actual finite-cutoff pinned plane
coefficients inherits their quarter-turn character at the same order. -/
theorem nativeUVC3TopPlaneLimit_quarterTurn_of_totalVariation {r q f : ℕ}
    [Nonempty (Fin (r + q))]
    (t : NativeUVC3TopDilation) (w : ℝ) (hw : 0 < w) (h : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hμ : Tendsto (fun M =>
      (nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j).etvDist μ) atTop (𝓝 0)) :
    let c : Bool → ℂ := fun ω => if ω then -Complex.I else Complex.I
    let a := (∏ i, c (χ i)) / (∏ i, if (α i).2 then c (α i).1 else 1)
    a • μ.map (fun x i => (-(x i).2, (x i).1)) = μ := by
  intro c a
  let R (x : (Fin f ⊕ Fin q) → ℝ × ℝ) (i : Fin f ⊕ Fin q) := (-(x i).2, (x i).1)
  let C (M : ℕ) := nativeUVC3TopPlaneCoefficient (r := r) t w h M χ α j
  have hR : Measurable R := by fun_prop
  have hmap := o4Coefficient_scaledMap_tendsto_of_totalVariation atTop C μ R hR a hμ
  have hmap' : Tendsto (fun M => (C M).etvDist (a • μ.map R)) atTop (𝓝 0) := by
    apply hmap.congr'
    filter_upwards [eventually_ge_atTop h] with M hM
    rw [show a • (C M).map R = C M from
      nativeUVC3TopPlaneCoefficient_quarterTurn t w hw h M hM χ α j]
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  refine le_antisymm (ge_of_tendsto (by simpa only [zero_add] using hmap'.add hμ) ?_) bot_le
  filter_upwards with M
  rw [VectorMeasure.etvDist_comm (C M) (a • μ.map R)]
  exact VectorMeasure.etvDist_triangle (a • μ.map R) (C M) μ

end TiltedIsing.Impl.Reference.Packet7R1
