-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryInteractionBudget
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryReferenceBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasExp

/-! # Absolute marked budget for the revised active auxiliary sector -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S" => U.sectorEquiv s
local notation "P" => auxiliaryPeriodMap S

/-- The raw mark index over one revised history consists of reference
incidences and labels with a nonempty block subfamily. -/
abbrev AuxiliaryLiftFirstHistoryMark (X : AuxiliaryInterfaceHistory S)
    (hS : AuxiliarySectorVerticalActive S) :=
  AuxiliaryReferenceMark U s ⊕ AuxiliaryLiftFirstInteractionMark U s X hS

/-- A finite multiset of raw marks, represented by its multiplicities. -/
abbrev AuxiliaryLiftFirstHistoryMarkConfig (X : AuxiliaryInterfaceHistory S)
    (hS : AuxiliarySectorVerticalActive S) :=
  AuxiliaryLiftFirstHistoryMark U s X hS →₀ ℕ

/-- The common tiling closure of the mark carrier in the reference. -/
def auxiliaryLiftFirstMarkFootprint (X : AuxiliaryInterfaceHistory S)
    (hS : AuxiliarySectorVerticalActive S) (m : AuxiliaryLiftFirstHistoryMark U s X hS) :
    Finset (U.family.Plaquette (some s)) :=
  auxiliaryNormalizedMarkFootprint U s (m.map id Prod.snd)

/-- Signed weight of the actual history and all its raw mark occurrences,
with each multiplicity divided by its factorial. -/
def auxiliaryLiftFirstHistoryMarkedConfigWeight (t : ℝ) (X : AuxiliaryInterfaceHistory S)
    (hS : AuxiliarySectorVerticalActive S)
    (c : AuxiliaryLiftFirstHistoryMarkConfig U s X hS) : ℝ :=
  Real.exp (-t * X.history.excess) *
    c.prod (fun m k => (m.elim (auxiliaryReferenceMarkWeight U s t)
      (auxiliaryLiftFirstInteractionWeight U s t)) ^ k / (k.factorial : ℝ))

private theorem liftFirstHistoryMarkedConfig_abs_window
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (t : ℝ) (ht : U.threshold ≤ t) (ht₃ : 4 * (C₀ : ℝ) * Real.log 3 ≤ t)
    (W : Finset (CylOrientedFace P)) (hW : X.history.LiftFirstExpandedFootprintsIn (W : Set _)) :
    (∑' c : AuxiliaryLiftFirstHistoryMarkConfig U s X hS,
      if ∀ m ∈ c.support, auxiliaryLiftFirstMarkFootprint U s X hS m ⊆ auxiliaryWindowContactFaces U s W
      then ENNReal.ofReal |auxiliaryLiftFirstHistoryMarkedConfigWeight U s t X hS c| else 0) ≤
      ENNReal.ofReal (Real.exp (3 * (U.normC * Real.exp (-U.normc * t)) * W.card)) *
        ENNReal.ofReal (Real.exp (-(t - U.normC * Real.exp (-U.normc * t)) * X.history.excess)) := by
  let w : AuxiliaryLiftFirstHistoryMark U s X hS → ℝ :=
    Sum.elim (auxiliaryReferenceMarkWeight U s t) (auxiliaryLiftFirstInteractionWeight U s t)
  let D := auxiliaryWindowContactFaces U s W
  let a := fun m => if auxiliaryLiftFirstMarkFootprint U s X hS m ⊆ D then |w m| else 0
  let δ := U.normC * Real.exp (-U.normc * t)
  have hδ : 0 ≤ δ := mul_nonneg U.normC_pos.le (Real.exp_nonneg _)
  have ha (m) : 0 ≤ a m := by unfold a; split_ifs <;> positivity
  have hR := auxiliaryReferenceMark_local_abs_le U s t ht D
  have hI := auxiliaryLiftFirstInteractionWeight_abs_le U s X hS t ht ht₃ W hW
  have hsplit (f : AuxiliaryReferenceMark U s ⊕ AuxiliaryLiftFirstInteractionMark U s X hS → ℝ≥0∞) :
      (∑' m, f m) = (∑' r, f (Sum.inl r)) + (∑' v, f (Sum.inr v)) := by
    rw [← (Equiv.sumEquivSigmaBool _ _).symm.tsum_eq, ENNReal.tsum_sigma', tsum_bool]
    rfl
  have hsa : (∑' m, ENNReal.ofReal (a m)) ≤
      ENNReal.ofReal ((3 * (W.card : ℝ) + X.history.excess) * δ) := by
    rw [hsplit]
    have hRef : (∑' r : AuxiliaryReferenceMark U s, ENNReal.ofReal (a (Sum.inl r))) ≤
        ENNReal.ofReal ((D.card : ℝ) * δ) := by
      refine (le_of_eq (tsum_congr fun r => ?_)).trans hR
      change ENNReal.ofReal (if auxiliaryReferenceMarkFootprint U s r ⊆ D
          then |auxiliaryReferenceMarkWeight U s t r| else 0) = _
      split_ifs <;> simp
    have hInt : (∑' v : AuxiliaryLiftFirstInteractionMark U s X hS, ENNReal.ofReal (a (Sum.inr v))) ≤
        ENNReal.ofReal ((2 * (W.card : ℝ) + X.history.excess) * δ) := by
      refine (ENNReal.tsum_le_tsum fun v => ?_).trans hI
      unfold a
      split_ifs <;> simp [w]
    have hD : (D.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_image_le
    have hE : 0 ≤ 2 * (W.card : ℝ) + X.history.excess :=
      (Nat.cast_nonneg _).trans (auxiliaryLiftFirstHistoryContactChange_card_le U s X hS W hW)
    refine (add_le_add hRef hInt).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hδ) (mul_nonneg hE hδ), ← add_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hδ)
  have hs : Summable a := by
    simpa only [ENNReal.toReal_ofReal (ha _)] using
      ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsa)
  have hsum : (∑' m, a m) ≤ (3 * (W.card : ℝ) + X.history.excess) * δ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg ha hs] at hsa
    have hE := (Nat.cast_nonneg (α := ℝ) _).trans (auxiliaryLiftFirstHistoryContactChange_card_le U s X hS W hW)
    have hnonneg : 0 ≤ 3 * (W.card : ℝ) + X.history.excess := by
      linarith [Nat.cast_nonneg (α := ℝ) W.card]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnonneg hδ)).mp hsa
  have hterm (c : AuxiliaryLiftFirstHistoryMarkConfig U s X hS) :
      (if ∀ m ∈ c.support, auxiliaryLiftFirstMarkFootprint U s X hS m ⊆ D
      then ENNReal.ofReal |auxiliaryLiftFirstHistoryMarkedConfigWeight U s t X hS c| else 0) ≤
      ENNReal.ofReal (Real.exp (-t * X.history.excess)) *
        ∏ m ∈ c.support, ENNReal.ofReal (a m ^ c m / ((c m).factorial : ℝ)) := by
    by_cases h : ∀ m ∈ c.support, auxiliaryLiftFirstMarkFootprint U s X hS m ⊆ D
    · rw [ite_eq_left h, auxiliaryLiftFirstHistoryMarkedConfigWeight, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        Finsupp.prod, Finset.abs_prod, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
      apply le_of_eq
      congr 1
      exact Finset.prod_congr rfl fun m hm => by simp [a, h m hm, w, abs_div, abs_pow]
    · rw [ite_eq_right h]
      exact bot_le
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl ((MarkedGas.tsum_config_le_exp a ha hs).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hsum)))).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply le_of_eq
  congr 2
  dsimp [δ]
  ring

/-- In the active auxiliary sector, the joint absolute sum of all history and mark configurations
supported in a finite reference window obeys the source's absolute budget (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem interfaceLiftFirstAuxiliaryMarkedWindow_absBudget :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ≥ t₀, ∀ (s : U.family.Sector)
      (hS : 0 < lozengeCount (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ (U.sectorEquiv s).matching 2)
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s)) ''
        orientedReferenceFaces (auxiliaryReference (U.sectorEquiv s)) →
      (∑' X : {X : AuxiliaryInterfaceHistory (U.sectorEquiv s) // X.history.LiftFirstExpandedFootprintsIn (W : Set _)},
        ∑' m : AuxiliaryLiftFirstHistoryMarkConfig U s X.1 hS,
          if ∀ a ∈ m.support,
            auxiliaryLiftFirstMarkFootprint U s X.1 hS a ⊆ auxiliaryWindowContactFaces U s W
          then ENNReal.ofReal |auxiliaryLiftFirstHistoryMarkedConfigWeight U s t X.1 hS m| else 0) ≤
        ENNReal.ofReal (Real.exp ((3 * (U.normC * Real.exp (-U.normc * t)) +
          C * Real.exp (-c * (t - U.normC * Real.exp (-U.normc * t)))) * (W.card : ℝ))) := by
  obtain ⟨C, c, tb, hC, hc, hbudget⟩ := interfaceLiftFirstAuxiliaryBudget
  refine ⟨C, c, max (max U.threshold (4 * (C₀ : ℝ) * Real.log 3)) (tb + U.normC), hC, hc, ?_⟩
  intro t ht s hS W hW
  let δ := U.normC * Real.exp (-U.normc * t)
  have htU : U.threshold ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht₃ : 4 * (C₀ : ℝ) * Real.log 3 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have hδ : δ ≤ U.normC := by
    simpa [δ] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr U.normc_pos.le)
        (U.threshold_pos.le.trans htU))) U.normC_pos.le
  have htb : tb ≤ t - δ := by linarith [(le_max_right _ _).trans ht]
  have h := hbudget (t - δ) htb (U.sectorEquiv s) W hW
  rw [auxiliaryLiftFirstHistorySum, ite_eq_left hS] at h
  refine (ENNReal.tsum_le_tsum fun (X : {X : AuxiliaryInterfaceHistory (U.sectorEquiv s) //
      X.history.LiftFirstExpandedFootprintsIn (W : Set _)}) =>
    liftFirstHistoryMarkedConfig_abs_window U s X.1 hS t htU ht₃ W X.2).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply le_of_eq
  congr 2
  dsimp [δ]
  ring

end
end TiltedIsing.Impl.Interface

/-!
## The active marked sum in a window, Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`] and 

* The perturbation U is fixed and the rate constants and threshold are chosen
 before the temperature, matching sector, and finite reference window W.
* The displayed sum is over actual active histories with revised expanded
 footprints in W and over all labelled multiplicities whose mark closures
 are contained in W. The summand takes the absolute value of the full
 history and factorial-weighted mark term.
* The rate is 3δ_t plus the revised positive history rate at t − δ_t,
 where δ_t = U.normC * exp (−U.normc * t).
-/
