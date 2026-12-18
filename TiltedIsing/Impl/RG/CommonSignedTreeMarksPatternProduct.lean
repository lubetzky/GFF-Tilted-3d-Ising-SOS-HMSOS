-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPatternActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksDegreeCosts
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import Mathlib.Tactic

/-! # Field factorials and source weights of the placed children -/

public section

namespace TiltedIsing.Impl.RG.P188

open Packet3
open scoped Classical BigOperators ENNReal NNReal

/-- The field convention cancels the outgoing factorial, leaving one
complete factorial for each original child. -/
theorem correctionNormalization_norm_div_factorial
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin r) (q+q+n)) :
    ‖jetKernelOneStepDatumNormalization f‖ / (n.factorial : ℝ) =
      ∏ i, ((f.words i).length.factorial : ℝ)⁻¹ := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [jetKernelOneStepDatumNormalization, norm_div, norm_natCast, norm_prod]
  rw [div_right_comm, div_self hn, one_div, Finset.prod_inv_distrib]

/-- The positive source radius contributes exactly one power for each
mark of the original labelled word, with the empty word included. -/
theorem correctionAllocated_degree_sum {r : ℕ} (l : SourceWord)
    (owner : Fin l.length → Fin r) :
    (∑ i, firstBulkSourceDegree (counts (subword l owner i).get)) = l.length := by
  simpa only [firstBulkSourceDegree, counts_degree] using item5_sum_subword_length l owner

/-- At a fixed placement, charge the residual Gram cost and the later
color count to the degree reserve of the child pattern product. -/
theorem correctionPattern_product_le
    {F : Weak51.Family} {β ξ η d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (ξ,η) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c D : Pos) (ρ : ℝ≥0)
    {s g : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hg : 0 ≤ g)
    (hD : 4 * max 1 c.val * max 1 (Real.sqrt g) ≤ D.val)
    {r q n : ℕ} (f : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (l : SourceWord) (owner : Fin l.length → Fin (r+1)) (y : Fin (q+q+n) → JetLeg × Pt) :
    let p : Fin (r+1) → CorrectionPattern := fun i =>
      ⟨(f.words i).length, y ∘ (f.words i).get, counts (subword l owner i).get⟩
    ENNReal.ofReal (c.val^n * (g*s)^(q-r) * (∏ i, (4 : ℝ)^(f.words i).length) *
      (∏ i, ‖correctionChildCoefficient T (p i).2.2 (p i).1 (p i).2.1‖ /
        (f.words i).length.factorial * Real.exp (a.val * anchoredTreeLength (correctionPatternSupport (p i)))) *
      (ρ : ℝ)^l.length) ≤ ∏ i, correctionPatternActivity T a D ρ (p i) := by
  intro p
  have hcost : c.val^n * (g*s)^(q-r) * (∏ i, (4 : ℝ)^(f.words i).length) ≤
      ∏ i, D.val^(f.words i).length := by
    refine (correctionDegreeCosts_le f c hs hs₁ hg).trans ?_
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun _ _ => pow_le_pow_left₀ (by positivity) hD _)
  let A (i : Fin (r+1)) := ‖correctionChildCoefficient T (p i).2.2 (p i).1 (p i).2.1‖ /
        (f.words i).length.factorial * Real.exp (a.val * anchoredTreeLength (correctionPatternSupport (p i)))
  have hA (i) : 0 ≤ A i := by dsimp [A]; positivity
  have hρ : (ρ : ℝ)^l.length = ∏ i : Fin (r+1), (ρ : ℝ)^firstBulkSourceDegree (p i).2.2 := by
    rw [Finset.prod_pow_eq_pow_sum]
    exact congrArg (HPow.hPow (ρ : ℝ)) (correctionAllocated_degree_sum l owner).symm
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcost (Finset.prod_nonneg fun i _ => hA i))
    (pow_nonneg ρ.property _))).trans_eq ?_
  change ENNReal.ofReal ((∏ i, D.val^(f.words i).length) * (∏ i, A i) *
    (ρ : ℝ)^l.length) = _
  rw [hρ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity [D.property, hA i])]
  apply Finset.prod_congr rfl
  intro i _
  unfold correctionPatternActivity A
  change ENNReal.ofReal _ = ENNReal.ofReal
    (‖correctionChildCoefficient T (p i).2.2 (p i).1 (p i).2.1‖ *
      (D.val^(f.words i).length / (f.words i).length.factorial) *
      (ρ : ℝ)^firstBulkSourceDegree (p i).2.2 *
      Real.exp (a.val * anchoredTreeLength (correctionPatternSupport (p i))))
  congr 1
  ring

end TiltedIsing.Impl.RG.P188
