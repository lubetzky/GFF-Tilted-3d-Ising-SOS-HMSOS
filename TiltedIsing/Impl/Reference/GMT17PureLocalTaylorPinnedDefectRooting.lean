-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPinnedDefectTuple
public import TiltedIsing.Impl.RG.FirstTreesPatternRooting

/-! # Moving the output pin to the first input

Only the positive envelope is relabelled. This keeps the grouped
signed comparison in its original order and pays the choice of an
incoming endpoint with the connected factorial.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

open Classical in
/-- A pinned sum over input tuples can be rooted at vertex zero
using symmetry of the Wick-tree envelope. The multiplier may depend
on total input valence, including an arity cutoff at that valence. -/
theorem sum_pinnedTaylorDefects_div_factorial_le_of_envelope
    {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (line : X → X → ℝ≥0∞) (hline : ∀ x y, line x y = line y x)
    (mass : Finset X → ℝ≥0∞) (scale : ℕ → ℝ≥0∞)
    (g : X) (F : (Fin (r+1) → Finset X) → ℝ≥0∞)
    (hF : ∀ U, F U ≤ if g ∈ Finset.univ.biUnion U then
      scale (∑ i, (U i).card) * firstTreePatternTupleWeight id mass line U else 0) :
    (∑ U, F U) / ((r+1).factorial : ℝ≥0∞) ≤
      (∑ U : Fin (r+1) → Finset X, if g ∈ U 0 then
        scale (∑ i, (U i).card) * firstTreePatternTupleWeight id mass line U else 0) /
        (r.factorial : ℝ≥0∞) := by
  let A (U : Fin (r+1) → Finset X) :=
    scale (∑ i, (U i).card) * firstTreePatternTupleWeight id mass line U
  let mark (S : Finset X) := if g ∈ S then (1 : ℝ≥0∞) else 0
  have hsymm (σ : Equiv.Perm (Fin (r+1))) (U : Fin (r+1) → Finset X) : A (U ∘ σ) = A U := by
    have hcard : (∑ i, ((U ∘ σ) i).card) = ∑ i, (U i).card :=
      Equiv.sum_comp σ (fun i => (U i).card)
    simp only [A, hcard, firstTreePatternTupleWeight_symmetric id mass line hline σ U]
  calc
    _ ≤ (∑ U, A U * ∑ i, mark (U i)) / ((r+1).factorial : ℝ≥0∞) := by
      refine ENNReal.div_le_div_right (Finset.sum_le_sum fun U _ => (hF U).trans ?_) _
      change (if g ∈ Finset.univ.biUnion U then A U else 0) ≤ _
      split_ifs with hg
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
        have hmark : 1 ≤ ∑ j, mark (U j) := by
          simpa only [mark, ite_eq_left hi] using
            (Finset.single_le_sum (f := fun j => mark (U j))
              (fun _ _ => zero_le) (Finset.mem_univ i))
        exact le_mul_of_one_le_right' hmark
      · exact zero_le
    _ = (∑ U, A U * mark (U 0)) / (r.factorial : ℝ≥0∞) := by
      simpa only [tsum_fintype] using firstTreeMarkedInput_factorial_cancel A mark hsymm
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hg : g ∈ U 0 <;> simp [mark, A, hg]

end TiltedIsing.Impl.Reference.GMT20Parameters
