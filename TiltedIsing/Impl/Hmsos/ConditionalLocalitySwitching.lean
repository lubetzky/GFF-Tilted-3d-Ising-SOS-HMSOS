-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourSwitchFull

/-! # Carrier-independent switching in total variation

The allowed-family switching argument of Proposition 6.9 [`prop:pi_decay`], depends only on
finite compatible families, a symmetric hard-core relation, and common nonnegative activities.
This module records its event-total-variation form without choosing a geometric polymer carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Ising TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Probability that a local observable falls in a prescribed set, written as its discrete
expectation. -/
def hmsosAllowedFamilyEventMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) {β : Type*} (observe : Finset G.Carrier → β) (E : Set β) : ℝ :=
  ∑' X : GasAllowedFamily (G := G) L,
    if observe X.1.1 ∈ E then probability π X else 0

/-- An arbitrary-valued observable determined by the polymer types in `A`. -/
def hmsosObservableOn {G : ContourGasCarrier} {β : Type*}
    (A : Set G.Carrier) (observe : Finset G.Carrier → β) : Prop :=
  ∀ X Y : Finset G.Carrier,
    (X : Set G.Carrier) ∩ A = (Y : Set G.Carrier) ∩ A → observe X = observe Y

/-- Event-supremum total variation between two local observable laws on allowed-family gases. -/
def hmsosAllowedFamilyTV {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) {β : Type*}
    (observe : Finset G.Carrier → β) : ℝ :=
  sSup {t : ℝ | ∃ E : Set β,
    t = |hmsosAllowedFamilyEventMass π observe E -
      hmsosAllowedFamilyEventMass ρ observe E|}

/-- Probability of the switching event under the product of the two allowed-family laws. -/
def hmsosAllowedFamilyJoinMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier) : ℝ :=
  ∑' p : GasAllowedPair (G := G) L M,
    if gasSwitchExceptional (G := G) A p then pairProbability π ρ p else 0

private theorem hmsosAllowedFamily_indicator_local {G : ContourGasCarrier}
    {β : Type*} (A : Set G.Carrier)
    (observe : Finset G.Carrier → β) (E : Set β)
    (hloc : hmsosObservableOn A observe) :
    ObservableOn A (fun X : Finset G.Carrier => if observe X ∈ E then (1 : ℝ) else 0) := by
  intro X Y hXY
  change (if observe X ∈ E then (1 : ℝ) else 0) =
    (if observe Y ∈ E then (1 : ℝ) else 0)
  rw [hloc X Y hXY]

private theorem hmsosAllowedFamily_eventMass_eq_expectation {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) {β : Type*} (observe : Finset G.Carrier → β) (E : Set β) :
    hmsosAllowedFamilyEventMass π observe E =
      expectation π (fun X => if observe X ∈ E then (1 : ℝ) else 0) := by
  unfold hmsosAllowedFamilyEventMass expectation
  apply tsum_congr
  intro X
  by_cases h : observe X.1.1 ∈ E <;> simp [h]

/-- For any two allowed subfamilies with common activities, the local event laws differ by at
most the probability that an observable component touches a type allowed in only one gas.
The proof uses the color exchange on whole union components and retains each polymer's full
internal type (Proposition 6.9 [`prop:pi_decay`]).

Statement (generic switching step):

```lean
theorem hmsosAllowedFamilyTV_le_joinMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    {β : Type*} (observe : Finset G.Carrier → β)
    (hloc : hmsosObservableOn A observe) :
    hmsosAllowedFamilyTV π ρ observe ≤ hmsosAllowedFamilyJoinMass π ρ A
```

`A` is the local type set;
`ContourGasCarrier.compatible_symm` is the symmetry of the incompatibility relation; `z` gives
the common nonnegative polymer activities; `π` and `ρ` are the two allowed-family laws; the
conclusion is the event-total-variation bound.
-/
theorem hmsosAllowedFamilyEventDifference_le_joinMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    {β : Type*} (observe : Finset G.Carrier → β)
    (hloc : hmsosObservableOn A observe) :
    ∀ E : Set β,
      |hmsosAllowedFamilyEventMass π observe E -
        hmsosAllowedFamilyEventMass ρ observe E| ≤
        hmsosAllowedFamilyJoinMass π ρ A := by
  intro E
  let f : Finset G.Carrier → ℝ := fun X => if observe X ∈ E then 1 else 0
  have hlocal : ObservableOn A f := hmsosAllowedFamily_indicator_local A observe E hloc
  have hboundedL : ∀ X : GasAllowedFamily (G := G) L, |f X.1.1| ≤ 1 := by
    intro X
    dsimp [f]
    split_ifs <;> norm_num
  have hboundedM : ∀ X : GasAllowedFamily (G := G) M, |f X.1.1| ≤ 1 := by
    intro X
    dsimp [f]
    split_ifs <;> norm_num
  have hpi : Integrable π f := integrable_of_bounded π f hboundedL
  have hrho : Integrable ρ f := integrable_of_bounded ρ f hboundedM
  have hswitch := coloredSwitch_integrable π ρ A f hlocal hpi hrho
  let q : GasAllowedPair (G := G) L M → ℝ := pairProbability π ρ
  let joined : GasAllowedPair (G := G) L M → ℝ := fun p =>
    if gasSwitchExceptional (G := G) A p then q p else 0
  let diff : GasAllowedPair (G := G) L M → ℝ := fun p =>
    if gasSwitchExceptional (G := G) A p then q p * (f p.1.1.val - f p.2.1.val) else 0
  have hπone : Integrable π (fun _ : Finset G.Carrier => (1 : ℝ)) :=
    integrable_of_bounded π (fun _ => 1) (K := 1) (by intro X; norm_num)
  have hρone : Integrable ρ (fun _ : Finset G.Carrier => (1 : ℝ)) :=
    integrable_of_bounded ρ (fun _ => 1) (K := 1) (by intro X; norm_num)
  have hpair := pair_integrable π ρ (fun _ : Finset G.Carrier => (1 : ℝ)) hπone hρone
  have hpair' : Summable (fun p : GasAllowedPair (G := G) L M => q p * (1 + 1)) := by
    simpa [q, pairProbability] using hpair
  have hq : Summable q := hpair'.of_nonneg_of_le
    (fun p => by
      change 0 ≤ probability π p.1 * probability ρ p.2
      exact mul_nonneg (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg))
    (fun p => by
      have hp : 0 ≤ q p := by
        change 0 ≤ probability π p.1 * probability ρ p.2
        exact mul_nonneg (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg)
      nlinarith)
  have hjoined : Summable joined := hq.of_nonneg_of_le
    (fun p => by
      dsimp [joined]
      split_ifs
      · dsimp [q, pairProbability]
        change 0 ≤ probability π p.1 * probability ρ p.2
        exact mul_nonneg (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg)
      · norm_num)
    (fun p => by
      dsimp [joined]
      split_ifs
      · exact le_rfl
      · have hp : 0 ≤ q p := by
          change 0 ≤ probability π p.1 * probability ρ p.2
          exact mul_nonneg (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg)
        exact hp)
  have hdiffBound (p : GasAllowedPair (G := G) L M) : ‖diff p‖ ≤ joined p := by
    by_cases he : gasSwitchExceptional (G := G) A p
    · have hqpos : 0 ≤ q p := by
        change 0 ≤ probability π p.1 * probability ρ p.2
        exact mul_nonneg (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg)
      have hf₁ : f p.1.val.val = 0 ∨ f p.1.val.val = 1 := by
        dsimp [f]
        split_ifs <;> simp
      have hf₂ : f p.2.val.val = 0 ∨ f p.2.val.val = 1 := by
        dsimp [f]
        split_ifs <;> simp
      simp only [diff, joined, if_pos he]
      have hdiff : |f p.1.val.val - f p.2.val.val| ≤ 1 := by
        rcases hf₁ with h₁ | h₁ <;> rcases hf₂ with h₂ | h₂ <;>
          rw [h₁, h₂] <;> norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hqpos]
      calc
        q p * |f p.1.val.val - f p.2.val.val| ≤ q p * 1 :=
          mul_le_mul_of_nonneg_left hdiff hqpos
        _ = q p := by ring
    · simp [diff, joined, he]
  have hsumBound := tsum_of_norm_bounded hjoined.hasSum hdiffBound
  have hid : expectation π f - expectation ρ f = ∑' p, diff p := by
    convert hswitch.2.2.2.1 using 1 <;> rfl
  have hmass : hmsosAllowedFamilyEventMass π observe E = expectation π f := by
    simpa [f] using hmsosAllowedFamily_eventMass_eq_expectation π observe E
  have hmass' : hmsosAllowedFamilyEventMass ρ observe E = expectation ρ f := by
    simpa [f] using hmsosAllowedFamily_eventMass_eq_expectation ρ observe E
  rw [hmass, hmass']
  calc
    |expectation π f - expectation ρ f| = ‖∑' p, diff p‖ := by
      rw [hid, Real.norm_eq_abs]
    _ ≤ ∑' p, joined p := hsumBound
    _ = hmsosAllowedFamilyJoinMass π ρ A := rfl

/-- The event-supremum total-variation distance is bounded by the probability of a union
component joining the observed types to types forbidden in one of the two allowed families. -/
theorem hmsosAllowedFamilyTV_le_joinMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier)
    {β : Type*} (observe : Finset G.Carrier → β)
    (hloc : hmsosObservableOn A observe) :
    hmsosAllowedFamilyTV π ρ observe ≤ hmsosAllowedFamilyJoinMass π ρ A := by
  apply csSup_le
  · refine ⟨0, ?_⟩
    refine ⟨∅, ?_⟩
    simp [hmsosAllowedFamilyEventMass]
  · intro t ht
    rcases ht with ⟨E, rfl⟩
    exact hmsosAllowedFamilyEventDifference_le_joinMass π ρ A observe hloc E

end
end TiltedIsing.Impl.Hmsos

end
