-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildHistoryMass
import Mathlib.Tactic

/-! # The uniform literal-pivot mass of the bare child at a fixed degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- The degree radius absorbs the two Fermi choices at each retained slot.
A uniform complete assigned-history cap therefore bounds any finite
selection of original bare child rows at a literal pivot, with just the
raw degree factorial outside the cap. -/
theorem uvPlaneChild_degreeMass_le_of_allMarks
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) (fast emit : Pt → ℂ)
    {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (κ s c : ℝ) (pin : Pt) (m : ℕ)
    {I : Type*} (history : I → UVPlanePositiveFastHistory) (hinj : Function.Injective history)
    (hdegree : ∀ i, (history i).2.2.val.degree = m)
    (child : I → ℝ≥0∞) (cap : ℝ≥0∞) :
    let B (v : ℝ) (h : UVPlanePositiveFastHistory) :=
      ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
        ENNReal.ofReal (Real.exp (c * Real.sqrt
          (s * h.2.2.val.outgoingLength (h.pinnedWord root pin x)))) *
          h.assignedMass D β ξ weights fast emit v κ s pin root x
    (∀ i, child i ≤ (2 : ℝ≥0∞)^m * (m.factorial : ℝ≥0∞) * B (t*b) (history i)) →
    (∑' h, B (2*(t*b)) h) ≤ cap →
    (∑' i, child i) ≤ (m.factorial : ℝ≥0∞) * cap := by
  intro B hchild hcap
  have hscale (h : UVPlanePositiveFastHistory) :
      B (2*(t*b)) h = (2 : ℝ≥0∞)^h.2.2.val.degree * B (t*b) h := by
    unfold B
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro root _
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    unfold UVPlanePositiveFastHistory.assignedMass
    dsimp only
    rw [mul_comm (2 : ℝ), h.2.2.val.mass_mul_radius fast fast (mul_nonneg ht hb)
      (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat]
    simp only [div_eq_mul_inv]
    ac_rfl
  calc
    _ ≤ ∑' i, (m.factorial : ℝ≥0∞) * B (2*(t*b)) (history i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      refine (hchild i).trans_eq ?_
      rw [hscale, hdegree]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl
        ((ENNReal.tsum_comp_le_tsum_of_injective hinj (B (2*(t*b)))).trans hcap)

end TiltedIsing.Impl.RG.Packet3
