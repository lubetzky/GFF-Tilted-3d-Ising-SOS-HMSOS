-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

/-! # The path and endpoint restriction on transported ordinary masses -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5AddressFamily

/-- Charge each recorded segment at its own shell. This positive
weight dominates the charge of every selected subset of segments
and keeps an ordinary endpoint restriction on the same occurrence. -/
@[expose] noncomputable def allSegmentsWeight (D : KernelChart) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (tags : List (Option ℕ))
    (lines : List Item5WickLink) (edges : List (Pt × Pt)) : ENNReal :=
  if keep tags then
    ENNReal.ofReal (Real.exp (τ *
      ((∑ l : Fin lines.length,
        let edge := lines.get l
        conditionalRGScaledEdgeLength (infraredScale D.shell edge.shell) edge.black edge.white) +
      ∑ l : Fin edges.length,
        let edge := edges.get l
        conditionalRGScaledEdgeLength (infraredScale D.shell 0) edge.1 edge.2)))
  else 0

/-- Any selected connecting exponential is bounded by the mass
transported with all its recorded segments. The restriction may require
a distinct ordinary endpoint. There is no assumption of positive
endpoint activity in this comparison. -/
theorem ofReal_markedMass_le_cutoffMass (A : Item5AddressFamily) (D : KernelChart)
    (F : Item5Cutoff) {τ : ℝ} (hτ : 0 ≤ τ)
    (tag : List (Option ℕ) → Prop) (keep : A.Ix → Prop) (path : A.ConnectingSegments)
    (hkeep : ∀ i, keep i → tag (A.ordinaryEndpoints i)) :
    ENNReal.ofReal (A.markedMass D F τ keep path) ≤
      A.cutoffMass F (allSegmentsWeight D τ tag) := by
  unfold markedMass cutoffMass
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  refine (Finset.sum_le_sum (fun i hi => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => bot_le))
  have hk := hkeep i (Finset.mem_filter.mp hi).2
  have hsum :
      (∑ l ∈ path i, A.segmentLength D i l) ≤ ∑ l, A.segmentLength D i l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro l _ _
      cases l <;> exact Real.sqrt_nonneg _)
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, allSegmentsWeight, ite_eq_left hk]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hτ
  rw [Fintype.sum_sum_type] at hsum
  exact hsum

end TiltedIsing.Impl.RG.Packet3.Item5AddressFamily
