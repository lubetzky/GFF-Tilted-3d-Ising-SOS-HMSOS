-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlacedBBF
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksRootedLine
import Mathlib.Tactic

/-! # Counting the full labels on the support lines -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped Classical BigOperators ENNReal NNReal

/-- Returning from full labels to physical supports counts a finite label
choice at each end of a selected line. Both choices are charged to that
line, so the rooted activity still uses the original physical support. -/
theorem correctionSupportEdge_expanded
    (k : FieldOccurrence → FieldOccurrence → ℝ≥0∞) (S T : Finset FieldOccurrence) :
    firstTreeSupportEdge (fun x y => 2*k x.1 y.1)
      (correctionExpandedSupport S) (correctionExpandedSupport T) =
    firstTreeSupportEdge (fun x y => (Fintype.card JetLeg : ℝ≥0∞)^2 * (2*k x y)) S T := by
  unfold firstTreeSupportEdge correctionExpandedSupport
  simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- The pointwise correction estimate supplies the full-label line bound
in the exact coordinates used in the placed BBF rows. -/
theorem correctionSite_line_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {a κ s Co : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hCo : 0 ≤ Co)
    (hrate : 2 * a * Real.sqrt (Real.sqrt 2) ≤ (κ / 2) * Real.sqrt s)
    (hpoint : ∀ u v : JetLeg × (ℤ × ℤ),
      ‖g.value u v‖ * jetKernelOneStepLineWeight κ s (u.2 - v.2) ≤
        Co * s ^ (1 + (u.1.2.order + v.1.2.order)))
    (u v : JetLeg × (ℤ × ℤ)) :
    ENNReal.ofReal (‖g.value u v‖ * Real.exp (2*a*occurrenceEdgeCost
      (correctionSite u).1 (correctionSite v).1)) ≤
      ENNReal.ofReal (Co * s * Real.exp (2*a) *
        jetKernelOneStepLineWeight (-(κ/2)) s
          ((correctionSite u).1.2 - (correctionSite v).1.2)) := by
  apply ENNReal.ofReal_le_ofReal
  simpa only [correctionSite, neg_neg, Prod.eta] using
    correctionSupportLine_le_of_pointwise g ha hs hs₁ hCo hrate hpoint
      (correctionSite u).1 (correctionSite v).1 u.1 v.1

end TiltedIsing.Impl.RG.P188
