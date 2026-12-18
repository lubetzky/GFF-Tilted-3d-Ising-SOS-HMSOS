-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
public import TiltedIsing.Impl.RG.JetKernelOneStepNormalization
import Mathlib.Tactic

/-!
# Actual field selections and compatible-history reserves
 The capacities here are the sizes of the
contracted complements of the selected retained occurrences. The proof
counts the actual compatible histories and then uses the compiled
binomial reserve; no history-count estimate is an input.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- `f,e` are complete and retained degrees; `q,b,w`
record the actual contracted occurrences for each retained selection.
`hcapacity` identifies each vertex's contracted occurrences with its
complement size, a defining selection property. The conclusion counts
all retained selections and all actual compatible histories. -/
theorem jetKernelOneStep_selected_histories_count {s : ℕ} (f e : Fin s → ℕ)
    (q : JetKernelOneStepSelections f e → ℕ)
    (b w : (A : JetKernelOneStepSelections f e) → Fin (q A) → Fin s)
    (hcapacity : ∀ A v, Nat.card {j : Fin (q A) ⊕ Fin (q A) //
      Sum.elim (b A) (w A) j = v} = f v - e v) :
    (∑ A : JetKernelOneStepSelections f e,
      (Nat.card (JetKernelOneStepWickHistories (b A) (w A)) : ℝ)) ≤
      (∏ i, ((f i).choose (e i) : ℝ)) *
        Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) := by
  have hp (A : JetKernelOneStepSelections f e) :
      (Nat.card (JetKernelOneStepWickHistories (b A) (w A)) : ℝ) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) := by
    have hh := jetKernelOneStep_wick_histories_card_le (b A) (w A)
    simp_rw [hcapacity A] at hh
    exact_mod_cast hh
  apply (Finset.sum_le_sum (fun A _ => hp A)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    jetKernelOneStepSelections_card, Nat.cast_prod]

/-- `E` is any subset of the possible retained-degree
box (for example the even nonconstant output sectors). Every retained
selection has its actual black/white contracted slots with the complement
capacities. The conclusion is the complete branching reserve for those
ACTUAL histories, including `1/s!` and the factor four for the scale change.
No signed-kernel or positive spatial integral bound is assumed here. -/
theorem jetKernelOneStep_selected_histories_branching_reserve {s : ℕ}
    (f : Fin s → ℕ) (hs : 2 ≤ s)
    (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (q : (e : Fin s → ℕ) → JetKernelOneStepSelections f e → ℕ)
    (b w : (e : Fin s → ℕ) → (A : JetKernelOneStepSelections f e) → Fin (q e A) → Fin s)
    (hcapacity : ∀ e ∈ E, ∀ A v, Nat.card {j : Fin (q e A) ⊕ Fin (q e A) //
      Sum.elim (b e A) (w e A) j = v} = f v - e v)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) :
    (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
      (∑ e ∈ E, (∑ A : JetKernelOneStepSelections f e,
        (Nat.card (JetKernelOneStepWickHistories (b e A) (w e A)) : ℝ)) *
          ∏ i, a ^ (e i) * τ ^ (f i - e i)) ≤
      4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s := by
  apply le_trans (b := (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
    (∑ e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)),
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ e ∈ E,
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
            ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i) := by
        apply Finset.sum_le_sum
        intro e he
        apply (mul_le_mul_of_nonneg_right
          (jetKernelOneStep_selected_histories_count f e (q e) (b e) (w e) (hcapacity e he))
          (Finset.prod_nonneg (fun i _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hτ _)))).trans_eq
        simp only [Finset.prod_mul_distrib]
        ac_rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => by positivity)
  · exact jetKernelOneStep_counted_branching_reserve f hs a τ lam ha hτ hlam hreserve

end TiltedIsing.Impl.RG
