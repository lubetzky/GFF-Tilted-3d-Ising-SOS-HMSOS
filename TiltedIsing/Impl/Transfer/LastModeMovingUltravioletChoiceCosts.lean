-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleWeights
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import Mathlib.Tactic

/-! # Gram and exterior costs of the moving ultraviolet choices -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- Complete the residual Gram budget of an actual contraction history by
padding its used fast slots. Every surviving external slot keeps its own
cost. The right side uses the original fast choice, so it is independent
of the contraction history (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_residualAndExternalCost_le_choiceCost {N r : ℕ}
    (colour : Fin N → Bool) (P : Finset (Fin N))
    (balance : firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack)
    (fast exterior : Fin N → ℝ) (hf : ∀ i, 1 ≤ fast i) (he : ∀ i, 0 ≤ exterior i)
    (history : ContractionHistory
      (firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack) r) :
    let role := firstTreeChoiceRole colour P
    let b := firstTreeRoleBlackSlot role balance
    let w := firstTreeRoleWhiteSlot role balance
    let e := firstTreeRoleExternalSlot role balance
    ((∏ i, fast (b (contractionResidualBlack history i))) *
      ∏ i, fast (w (contractionResidualWhite history i))) *
      (∏ i, exterior (e i)) ≤ (∏ i ∈ P, fast i) * ∏ i ∈ Pᶜ, exterior i := by
  intro role b w e
  let cost := P.piecewise fast exterior
  have pad {k l : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 1 ≤ f i) (j : Fin l ↪ Fin k) :
      (∏ i, f (j i)) ≤ ∏ i, f i := by
    rw [← Finset.prod_image j.injective.injOn]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun i _ => zero_le_one.trans (hf i)) (fun i _ _ => hf i)
  have mem (i : Fin N) (h : role i ≠ .external) : i ∈ P := by
    by_contra hn
    exact h (by simp [role, firstTreeChoiceRole, hn])
  have hb (i) : cost (b i) = fast (b i) :=
    Finset.piecewise_eq_of_mem _ _ _ (mem _ (by simp [b, firstTreeRoleBlackSlot_role]))
  have hw (i) : cost (w i) = fast (w i) :=
    Finset.piecewise_eq_of_mem _ _ _ (mem _ (by simp [w, firstTreeRoleWhiteSlot_role]))
  have hx (i) : cost (e i) = exterior (e i) := by
    have hrole : role (e i) = .external := firstTreeBalancedRoleEnum_external role balance i
    have hn : e i ∉ P := by
      intro hp
      cases hc : colour (e i) <;> simp [role, firstTreeChoiceRole, hp, hc] at hrole
    exact Finset.piecewise_eq_of_notMem _ _ _ hn
  have hprod : (∏ i, cost i) = (∏ i ∈ P, fast i) * ∏ i ∈ Pᶜ, exterior i := by
    simp only [cost, Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  rw [← hprod, firstTreeRole_product role balance cost]
  change _ ≤ ((∏ i, cost (b i)) * ∏ i, cost (w i)) * ∏ i, cost (e i)
  simp_rw [hb, hw, hx]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => he (e i))
  exact mul_le_mul (pad (fast ∘ b) (fun i => hf (b i)) (contractionResidualBlack history))
    (pad (fast ∘ w) (fun i => hf (w i)) (contractionResidualWhite history))
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (hf _))
    (Finset.prod_nonneg fun i _ => zero_le_one.trans (hf _))

/-- Sum the completed independent costs over the balanced choices of the
BBF expansion. The result allows the actual exterior costs even when they
vanish on interior slots. -/
theorem lastMode_balancedChoiceCost_sum_le {N : ℕ}
    (colour : Fin N → Bool) (fast exterior : Fin N → ℝ)
    (hf : ∀ i, 0 ≤ fast i) (he : ∀ i, 0 ≤ exterior i) :
    (∑ P : {P : Finset (Fin N) //
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack},
      (∏ i ∈ P.val, fast i) * ∏ i ∈ P.valᶜ, exterior i) ≤
      ∏ i, (fast i + exterior i) := by
  let balanced (P : Finset (Fin N)) :=
    firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack
  let cost (P : Finset (Fin N)) := (∏ i ∈ P, fast i) * ∏ i ∈ Pᶜ, exterior i
  calc
    (∑ P : {P // balanced P}, cost P.val) =
        ∑ P ∈ Finset.univ.filter balanced, cost P :=
      (Finset.sum_subtype (Finset.univ.filter balanced) (by simp) cost).symm
    _ ≤ ∑ P, cost P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun P _ _ => mul_nonneg (Finset.prod_nonneg fun i _ => hf i)
          (Finset.prod_nonneg fun i _ => he i))
    _ = _ := firstTreeSlotChoiceSum fast exterior

end TiltedIsing.Impl.Transfer
