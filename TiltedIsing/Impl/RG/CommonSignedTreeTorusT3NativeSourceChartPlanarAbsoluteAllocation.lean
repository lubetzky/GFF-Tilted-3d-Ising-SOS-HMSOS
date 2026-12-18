-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Reindex the absolute planar allocation sum by canonical colours -/

public section

namespace TiltedIsing.Impl.RG

/-- Move the finite sum over nonempty allocations inside each canonical
colour, retaining joint summability across connected orders. -/
theorem sourcedPlanarColourMass_summable_of_grouped_allocations
    (mass : (r : ℕ) → JetKernelOneStepColorDatum (r + 1) → (Fin (r + 1) → Bool) → ℝ)
    (hn : ∀ r d a, 0 ≤ mass r d a)
    (h : Summable (fun z : Σ r : ℕ, Fin (r + 1) → ℕ =>
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (z.1 + 1) => false),
        ∑ b : {b // b ∈ jetKernelOneStepRetainedBox z.2}, ∑ S, ∑ c,
          mass z.1 (jetKernelOneStepDatumOfFiber (by omega) z.2 b.val S c) a)) :
    Summable (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1) =>
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (z.1 + 1) => false), mass z.1 z.2 a) := by
  classical
  apply sourcedPlanarColourMass_summable_of_grouped
    (fun r d => ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), mass r d a)
    (fun r d => Finset.sum_nonneg fun a _ => hn r d a)
  refine h.congr fun z => ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm]

/-- Assemble the signed order on each lift once the individual allocations
have absolute fibre bounds and their combined colour majorant is summable. -/
theorem sourcedPlanarOrder_lift_summable_of_allocationMass
    {Y : Type*}
    (f : (r : ℕ) → JetKernelOneStepColorDatum (r + 1) → (Fin (r + 1) → Bool) → Y → ℂ)
    (hF : ∀ r d a, a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false) →
      Summable (fun y => ‖f r d a y‖))
    (hMass : Summable (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1) =>
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (z.1 + 1) => false),
        ∑' y, ‖f z.1 z.2 a y‖)) :
    Summable (fun p : Y × ℕ =>
      ‖∑' d : JetKernelOneStepColorDatum (p.2 + 1),
        ∑ a ∈ Finset.univ.erase (fun _ : Fin (p.2 + 1) => false), f p.2 d a p.1‖) := by
  let A (r : ℕ) := Finset.univ.erase (fun _ : Fin (r + 1) => false)
  let F (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) (y : Y) := ∑ a ∈ A r, f r d a y
  let B (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) (y : Y) := ∑ a ∈ A r, ‖f r d a y‖
  have hB (r d) : Summable (B r d) := summable_sum fun a ha => hF r d a ha
  have hPoint (r d y) : ‖F r d y‖ ≤ B r d y := norm_sum_le _ _
  have hAbs (r d) : Summable (fun y => ‖F r d y‖) :=
    (hB r d).of_nonneg_of_le (fun _ => norm_nonneg _) (hPoint r d)
  apply sourcedPlanarOrder_lift_summable_of_colourMass F hAbs
  refine hMass.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun z => ?_
  refine ((hAbs z.1 z.2).tsum_le_tsum (hPoint z.1 z.2) (hB z.1 z.2)).trans_eq ?_
  exact Summable.tsum_finsetSum (fun a ha => hF z.1 z.2 a ha)

end TiltedIsing.Impl.RG
