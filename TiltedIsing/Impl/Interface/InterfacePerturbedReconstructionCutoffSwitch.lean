-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionExceptional
import Mathlib.Data.Finset.Powerset

/-! # The marked switch on truncated histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α]
  {C₀ : ℕ} (F : InterfaceContactFamily C₀) (w : Option F.Sector)
  (compatible : α → α → Prop) (change : α → Finset (F.Plaquette w))
  (observed : α → Prop)

local notation "Pair" => InterfacePerturbedMarkedPair α (F.Label w)
local notation "swap" => interfacePerturbedPairSwitch F w compatible change observed

/-- Permitted pairs comprise a full and a restricted history. They use the
same lists before the further window restriction, and each group list is
compatible (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedAllowedPair (groups restricted : Finset α)
    (marks retained : Finset (F.Label w)) (p : Pair) : Prop :=
  p.1.1 ⊆ groups ∧ p.1.2 ⊆ marks ∧ p.2.1 ⊆ restricted ∧ p.2.2 ⊆ retained ∧
    (p.1.1 : Set α).Pairwise compatible ∧ (p.2.1 : Set α).Pairwise compatible

/-- Restricting both lists gives a finite pair space even when the complete
state and label carriers are infinite. -/
theorem interfacePerturbedAllowedPair_finite (groups restricted : Finset α)
    (marks retained : Finset (F.Label w)) :
    Finite {p : Pair // interfacePerturbedAllowedPair F w compatible groups restricted marks retained p} := by
  let f (p : {p : Pair // interfacePerturbedAllowedPair F w compatible groups restricted marks retained p}) :
      (↥groups.powerset × ↥marks.powerset) × (↥restricted.powerset × ↥retained.powerset) :=
    ((⟨p.1.1.1, Finset.mem_powerset.mpr p.2.1⟩, ⟨p.1.1.2, Finset.mem_powerset.mpr p.2.2.1⟩),
      (⟨p.1.2.1, Finset.mem_powerset.mpr p.2.2.2.1⟩, ⟨p.1.2.2, Finset.mem_powerset.mpr p.2.2.2.2.1⟩))
  apply Finite.of_injective f
  intro p q h
  apply Subtype.ext
  exact congrArg (fun z : (↥groups.powerset × ↥marks.powerset) ×
      (↥restricted.powerset × ↥retained.powerset) =>
    ((z.1.1.1, z.1.2.1), (z.2.1.1, z.2.2.1))) h

/-- On an allowed pair, the raw graph switch fails the cutoffs exactly when
an observed component contains a forbidden object (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedPairSwitch_allowed_iff_not_exceptional
    (hSym : Std.Symm compatible) (groups restricted : Finset α)
    (marks retained : Finset (F.Label w)) (hg : restricted ⊆ groups)
    (hm : retained ⊆ marks) (p : Pair)
    (hp : interfacePerturbedAllowedPair F w compatible groups restricted marks retained p) :
    interfacePerturbedAllowedPair F w compatible groups restricted marks retained (swap p) ↔
      ¬ interfacePerturbedSwitchExceptional F w compatible change p.1.1 p.2.1
        p.1.2 p.2.2 observed restricted retained := by
  rcases hp with ⟨hl, hml, hr, hmr, hcl, hcr⟩
  let move := interfacePerturbedSwitchSelection F w compatible change
    (p.1.1 ∪ p.2.1) (p.1.2 ∪ p.2.2) observed
  constructor
  · rintro ⟨_, _, hr', hmr', _, _⟩ (⟨g, hgl, hmove, hbad⟩ | ⟨m, hml, hmove, hbad⟩)
    · change move (.inl g) = true at hmove
      apply hbad
      apply hr'
      change g ∈ interfacePerturbedSwitch (fun x => move (.inl x)) p.2.1 p.1.1
      rw [mem_interfacePerturbedSwitch, hmove]
      exact hgl
    · change move (.inr m) = true at hmove
      apply hbad
      apply hmr'
      change m ∈ interfacePerturbedSwitch (fun x => move (.inr x)) p.2.2 p.1.2
      rw [mem_interfacePerturbedSwitch, hmove]
      exact hml
  · intro hgood
    have hc := (interfacePerturbedSwitchSelection_edge_conditions F w compatible change
      p.1.1 p.2.1 p.1.2 p.2.2 observed).1
    have hrr := interfacePerturbedSwitch_restricted_of_not_exceptional F w compatible change
      p.1.1 p.2.1 p.1.2 p.2.2 observed restricted retained hr hmr hgood
    refine ⟨interfacePerturbedSwitch_subset _ _ _ _ hl (fun g hg' _ => hg (hr hg')),
      interfacePerturbedSwitch_subset _ _ _ _ hml (fun m hm' _ => hm (hmr hm')),
      hrr.1, hrr.2, ?_, ?_⟩
    · exact interfacePerturbedSwitch_compatible _ _ _ compatible hSym hcl hcr hc
    · exact interfacePerturbedSwitch_compatible _ _ _ compatible hSym hcr hcl
        (fun a ha b hb hbad => (hc b hb a ha (fun h => hbad (hSym.symm b a h))).symm)

/-- Restrict an involution to a predicate by fixing points whose partners fail it. -/
theorem interfacePerturbedGuardedSwitch_involutive {State : Type*} (s : State → State)
    (hs : Function.Involutive s) (valid : State → Prop) [DecidablePred valid] :
    Function.Involutive (fun p : {x // valid x} =>
      if h : valid (s p.1) then ⟨s p.1, h⟩ else p) := by
  intro p
  by_cases h : valid (s p.1)
  · have h' : valid (s (s p.1)) := by
      rw [hs p.1]
      exact p.2
    simp only [dite_eq_left h, dite_eq_left h']
    exact Subtype.ext (hs p.1)
  · simp only [dite_eq_right h]

/-- The switch is a self-equivalence of the actual allowed pair space, using
the identity on exceptional pairs. The gate also works when both cutoffs are
the full cutoff, as for covariance. -/
def interfacePerturbedPairSwitchOn (allowed : Pair → Prop) :
    {p : Pair // allowed p} ≃ {p : Pair // allowed p} := by
  let f : {p : Pair // allowed p} → {p : Pair // allowed p} := fun p =>
    if h : allowed (swap p.1) then ⟨swap p.1, h⟩ else p
  have hinv : Function.Involutive f := interfacePerturbedGuardedSwitch_involutive swap
    (interfacePerturbedPairSwitch_involutive F w compatible change observed) allowed
  exact ⟨f, f, hinv, hinv⟩

/-- On a nonexceptional pair the self-equivalence acts by the raw switch. -/
theorem interfacePerturbedPairSwitchOn_apply_of_allowed (allowed : Pair → Prop)
    (p : {p : Pair // allowed p}) (hp : allowed (swap p.1)) :
    (interfacePerturbedPairSwitchOn F w compatible change observed allowed p).1 = swap p.1 := by
  unfold interfacePerturbedPairSwitchOn
  exact congrArg Subtype.val (dite_eq_left hp)

/-- The self-equivalence fixes a pair whose raw switch leaves the allowed space. -/
theorem interfacePerturbedPairSwitchOn_apply_of_forbidden (allowed : Pair → Prop)
    (p : {p : Pair // allowed p}) (hp : ¬ allowed (swap p.1)) :
    interfacePerturbedPairSwitchOn F w compatible change observed allowed p = p := by
  unfold interfacePerturbedPairSwitchOn
  exact dite_eq_right hp

/-- The exceptional event is invariant under the switch on the allowed space. -/
theorem interfacePerturbedPairSwitchOn_allowed_iff (allowed : Pair → Prop)
    (p : {p : Pair // allowed p}) :
    allowed (swap (interfacePerturbedPairSwitchOn F w compatible change observed allowed p).1) ↔
      allowed (swap p.1) := by
  by_cases hp : allowed (swap p.1)
  · rw [interfacePerturbedPairSwitchOn_apply_of_allowed F w compatible change observed allowed p hp,
      interfacePerturbedPairSwitch_involutive F w compatible change observed p.1]
    exact iff_of_true p.2 hp
  · rw [interfacePerturbedPairSwitchOn_apply_of_forbidden F w compatible change observed
      allowed p hp]

/-- Gating the raw switch preserves the marked Boltzmann product on the
allowed pair space (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedPairSwitchOn_weight
    (β : ℝ) (ref : Finset (F.Plaquette w)) (energy : α → ℝ)
    (allowed : Pair → Prop) (p : {p : Pair // allowed p}) :
    let weight (s : Finset α × Finset (F.Label w)) :=
      interfacePerturbedPositiveMarkedHistoryWeight F β w
        (interfacePerturbedToggleFaces F w ref change s.1) (∑ g ∈ s.1, energy g) s.2
    let q := (interfacePerturbedPairSwitchOn F w compatible change observed allowed p).1
    weight q.1 * weight q.2 = weight p.1.1 * weight p.1.2 := by
  intro weight q
  by_cases hp : allowed (swap p.1)
  · dsimp only [q]
    rw [interfacePerturbedPairSwitchOn_apply_of_allowed F w compatible change observed allowed p hp]
    exact interfacePerturbedPairSwitch_weight F w compatible change observed β ref energy p.1
  · dsimp only [q]
    rw [interfacePerturbedPairSwitchOn_apply_of_forbidden F w compatible change observed
      allowed p hp]

/-- On a good pair the switch exchanges both complete observation lists.
The common-list cutoff has no effect on the observation rule. -/
theorem interfacePerturbedPairSwitchOn_observations_of_allowed (allowed : Pair → Prop)
    (p : {p : Pair // allowed p}) (hp : allowed (swap p.1)) :
    let q := (interfacePerturbedPairSwitchOn F w compatible change observed allowed p).1
    q.1.1.filter observed = p.1.2.1.filter observed ∧
      q.2.1.filter observed = p.1.1.1.filter observed := by
  dsimp only
  rw [interfacePerturbedPairSwitchOn_apply_of_allowed F w compatible change observed allowed p hp]
  constructor
  · exact interfacePerturbedSwitch_observation F w compatible change
      p.1.1.1 p.1.2.1 p.1.1.2 p.1.2.2 observed
  · simpa only [interfacePerturbedPairSwitch, Finset.union_comm] using
      interfacePerturbedSwitch_observation F w compatible change
        p.1.2.1 p.1.1.1 p.1.2.2 p.1.1.2 observed

end
end TiltedIsing.Impl.Interface
