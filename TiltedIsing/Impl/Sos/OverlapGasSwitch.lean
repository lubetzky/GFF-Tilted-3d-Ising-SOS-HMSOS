-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasLaws
import Mathlib.Tactic

/-! # Full-state colored switching and cancellation

The full source statement of `prop:pi_decay#colored-switch`, the proof of Proposition 6.9 [`prop:pi_decay`].
The carrier keeps all internal polymer descriptions; only sampled families
are finite. L1 summability is the source integrability condition.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open TiltedIsing.Impl.Tetris
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier}

/-- The full observable difference changes sign off the exceptional event. -/
theorem switch_difference {L M : Set G.Carrier} (A : Set G.Carrier)
    (F : Finset G.Carrier → ℝ) (hF : ObservableOn A F)
    (p : GasAllowedPair (G := G) L M) (he : ¬ gasSwitchExceptional (G := G) A p) :
    F (gasColoredSwitch (G := G) A p).1.val.val -
        F (gasColoredSwitch (G := G) A p).2.val.val =
      -(F p.1.val.val - F p.2.val.val) := by
  obtain ⟨h₁,h₂⟩ := gasColoredSwitch_observableTypes (G := G) A p he
  rw [hF _ _ h₁,hF _ _ h₂]
  ring

/-- The contribution from the complement of the exceptional event vanishes. -/
theorem switch_complement {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    (F : Finset G.Carrier → ℝ) (hF : ObservableOn A F) :
    (∑' p : GasAllowedPair (G := G) L M, if gasSwitchExceptional (G := G) A p then 0 else
      pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)) = 0 := by
  let g : GasAllowedPair (G := G) L M → ℝ := fun p =>
    if gasSwitchExceptional (G := G) A p then 0 else
      pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)
  let e : GasAllowedPair (G := G) L M ≃ GasAllowedPair (G := G) L M :=
    { toFun := gasColoredSwitch (G := G) A
      invFun := gasColoredSwitch (G := G) A
      left_inv := gasColoredSwitch_involutive (G := G) A
      right_inv := gasColoredSwitch_involutive (G := G) A }
  have hg (p : GasAllowedPair (G := G) L M) : g (e p) = -g p := by
    change g (gasColoredSwitch (G := G) A p) = -g p
    dsimp only [g]
    by_cases he : gasSwitchExceptional (G := G) A p
    · simp [he,(gasColoredSwitch_exceptional (G := G) A p).mpr he]
    · rw [if_neg he,if_neg ((gasColoredSwitch_exceptional (G := G) A p).not.mpr he),
        switch_probability,switch_difference A F hF p he]
      ring
  have hsum := e.tsum_eq g
  simp_rw [hg] at hsum
  rw [tsum_neg] at hsum
  change (∑' p, g p) = 0
  linarith

/-- `prop:pi_decay#colored-switch`, with full internal states retained
(the proof of Proposition 6.9 [`prop:pi_decay`]). The two normalized hard-core gases have common
activities and arbitrary allowed-type restrictions. -/
theorem coloredSwitch_integrable {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    (F : Finset G.Carrier → ℝ) (hF : ObservableOn A F)
    (hπ : Integrable π F) (hρ : Integrable ρ F) :
    Function.Involutive (gasColoredSwitch (G := G) (L := L) (M := M) A) ∧
    (∀ p : GasAllowedPair (G := G) L M,
      familyWeight G z (gasColoredSwitch (G := G) A p).1.val *
          familyWeight G z (gasColoredSwitch (G := G) A p).2.val =
        familyWeight G z p.1.val * familyWeight G z p.2.val) ∧
    (∀ p : GasAllowedPair (G := G) L M,
      pairProbability π ρ (gasColoredSwitch (G := G) A p) = pairProbability π ρ p) ∧
    (expectation π F - expectation ρ F =
      ∑' p : GasAllowedPair (G := G) L M, if gasSwitchExceptional (G := G) A p then
        pairProbability π ρ p * (F p.1.val.val - F p.2.val.val) else 0) ∧
    (|expectation π F - expectation ρ F| ≤
      ∑' p : GasAllowedPair (G := G) L M, if gasSwitchExceptional (G := G) A p then
        pairProbability π ρ p * (|F p.1.val.val| + |F p.2.val.val|) else 0) := by
  let H : GasAllowedPair (G := G) L M → ℝ := fun p =>
    pairProbability π ρ p * (|F p.1.val.val| + |F p.2.val.val|)
  let a : GasAllowedPair (G := G) L M → ℝ := fun p =>
    if gasSwitchExceptional (G := G) A p then
      pairProbability π ρ p * (F p.1.val.val - F p.2.val.val) else 0
  let b : GasAllowedPair (G := G) L M → ℝ := fun p =>
    if gasSwitchExceptional (G := G) A p then 0 else
      pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)
  have hH : Summable H := pair_integrable π ρ F hπ hρ
  have hHnonneg (p : GasAllowedPair (G := G) L M) : 0 ≤ H p := by
    dsimp [H,pairProbability,probability]
    positivity
  have haBound (p : GasAllowedPair (G := G) L M) : ‖a p‖ ≤ H p := by
    dsimp only [a]
    split_ifs
    · exact pair_difference_bound π ρ F p
    · simpa using hHnonneg p
  have hbBound (p : GasAllowedPair (G := G) L M) : ‖b p‖ ≤ H p := by
    dsimp only [b]
    split_ifs
    · simpa using hHnonneg p
    · exact pair_difference_bound π ρ F p
  have ha : Summable a := hH.of_norm_bounded haBound
  have hb : Summable b := hH.of_norm_bounded hbBound
  have hid : expectation π F - expectation ρ F = ∑' p, a p := by
    rw [← pair_difference π ρ F hπ hρ]
    have heq : (fun p : GasAllowedPair (G := G) L M =>
        pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)) = fun p => a p + b p := by
      funext p
      dsimp only [a,b]
      split_ifs <;> simp
    rw [heq,ha.tsum_add hb]
    have hc : (∑' p, b p) = 0 := switch_complement π ρ A F hF
    rw [hc,add_zero]
  refine ⟨gasColoredSwitch_involutive (G := G) A,
    gasColoredSwitch_weight (G := G) z A,switch_probability π ρ A,hid,?_⟩
  let H' : GasAllowedPair (G := G) L M → ℝ := fun p =>
    if gasSwitchExceptional (G := G) A p then H p else 0
  have hH' : Summable H' := hH.of_nonneg_of_le
    (fun p => by dsimp only [H']; split_ifs <;> simp [hHnonneg p])
    (fun p => by dsimp only [H']; split_ifs <;> simp [hHnonneg p])
  have hbound (p : GasAllowedPair (G := G) L M) : ‖a p‖ ≤ H' p := by
    dsimp only [a,H']
    split_ifs
    · exact pair_difference_bound π ρ F p
    · simp
  rw [hid]
  exact_mod_cast tsum_of_norm_bounded hH'.hasSum hbound

/-- Every bounded observable is integrable in a normalized gas. -/
theorem integrable_of_bounded {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (F : Finset G.Carrier → ℝ) {K : ℝ}
    (hK : ∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K) : Integrable π F := by
  apply Summable.of_nonneg_of_le
    (fun X => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun X => mul_le_mul_of_nonneg_left (hK X) ENNReal.toReal_nonneg)
    ((probability_summable π).mul_right K)

/-- `prop:pi_decay#colored-switch` for the source bounded observables,
retaining arbitrary internal polymer states (the proof of Proposition 6.9 [`prop:pi_decay`]). -/
theorem coloredSwitch {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    (F : Finset G.Carrier → ℝ) (hF : ObservableOn A F)
    (hbounded : ∃ K : ℝ,
      (∀ X : GasAllowedFamily (G := G) L, |F X.val.val| ≤ K) ∧
      (∀ Y : GasAllowedFamily (G := G) M, |F Y.val.val| ≤ K)) :
    Function.Involutive (gasColoredSwitch (G := G) (L := L) (M := M) A) ∧
    (∀ p : GasAllowedPair (G := G) L M,
      familyWeight G z (gasColoredSwitch (G := G) A p).1.val *
          familyWeight G z (gasColoredSwitch (G := G) A p).2.val =
        familyWeight G z p.1.val * familyWeight G z p.2.val) ∧
    (∀ p : GasAllowedPair (G := G) L M,
      pairProbability π ρ (gasColoredSwitch (G := G) A p) = pairProbability π ρ p) ∧
    (expectation π F - expectation ρ F =
      ∑' p : GasAllowedPair (G := G) L M, if gasSwitchExceptional (G := G) A p then
        pairProbability π ρ p * (F p.1.val.val - F p.2.val.val) else 0) ∧
    (|expectation π F - expectation ρ F| ≤
      ∑' p : GasAllowedPair (G := G) L M, if gasSwitchExceptional (G := G) A p then
        pairProbability π ρ p * (|F p.1.val.val| + |F p.2.val.val|) else 0) := by
  obtain ⟨K,hL,hM⟩ := hbounded
  exact coloredSwitch_integrable π ρ A F hF
    (integrable_of_bounded π F hL) (integrable_of_bounded ρ F hM)

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas

