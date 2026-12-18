-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionCutoffSwitch
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLocalityProbabilities

/-! # The finite marked pair carrier, its switch equivalence and its exceptional event

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`], first half of
the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). For finite lists of groups and contact marks, the full and the
restricted marked states, the switch of the components meeting the observation set as an `Equiv`
of the product of the two state spaces, and the resulting bound of the difference of the two
event probabilities by the exceptional pair mass.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped Classical
noncomputable section

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (F : InterfaceContactFamily C₀)
  (w : Option F.Sector) (compatible : α → α → Prop) (change : α → Finset (F.Plaquette w))
  (observed : α → Prop)

/-- Marked states over finite lists of groups and labels: compatible group lists and label lists
inside the cutoffs. -/
abbrev InterfacePerturbedMarkedState (groups : Finset α) (marks : Finset (F.Label w)) :=
  {s : Finset α × Finset (F.Label w) //
    s.1 ⊆ groups ∧ s.2 ⊆ marks ∧ (s.1 : Set α).Pairwise compatible}

/-- The pair of a full and a restricted marked state is an allowed pair. -/
def interfacePerturbedMarkedPairEquiv (groups restricted : Finset α)
    (marks retained : Finset (F.Label w)) :
    InterfacePerturbedMarkedState F w compatible groups marks ×
        InterfacePerturbedMarkedState F w compatible restricted retained ≃
      {p : InterfacePerturbedMarkedPair α (F.Label w) //
        interfacePerturbedAllowedPair F w compatible groups restricted marks retained p} where
  toFun s := ⟨(s.1.1, s.2.1), s.1.2.1, s.1.2.2.1, s.2.2.1, s.2.2.2.1, s.1.2.2.2, s.2.2.2.2⟩
  invFun p := (⟨p.1.1, p.2.1, p.2.2.1, p.2.2.2.2.2.1⟩, ⟨p.1.2, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.2⟩)
  left_inv s := rfl
  right_inv p := rfl

theorem interfacePerturbedMarkedState_finite (groups : Finset α) (marks : Finset (F.Label w)) :
    Finite (InterfacePerturbedMarkedState F w compatible groups marks) := by
  let f (s : InterfacePerturbedMarkedState F w compatible groups marks) :
      ↥groups.powerset × ↥marks.powerset :=
    (⟨s.1.1, Finset.mem_powerset.mpr s.2.1⟩, ⟨s.1.2, Finset.mem_powerset.mpr s.2.2.1⟩)
  apply Finite.of_injective f
  intro s t h
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : ↥groups.powerset × ↥marks.powerset => z.1.1) h)
    (congrArg (fun z : ↥groups.powerset × ↥marks.powerset => z.2.1) h)

variable (β : ℝ) (ref : Finset (F.Plaquette w)) (energy : α → ℝ)

/-- The positive marked Boltzmann weight of a marked state (eq. (6.33) [`eq:interface-perturbed-positive-mark-weight`]). -/
def interfacePerturbedMarkedStateWeight (s : Finset α × Finset (F.Label w)) : ℝ :=
  interfacePerturbedPositiveMarkedHistoryWeight F β w
    (interfacePerturbedToggleFaces F w ref change s.1) (∑ g ∈ s.1, energy g) s.2

theorem interfacePerturbedMarkedStateWeight_nonneg (s : Finset α × Finset (F.Label w)) :
    0 ≤ interfacePerturbedMarkedStateWeight F w change β ref energy s := by
  unfold interfacePerturbedMarkedStateWeight interfacePerturbedPositiveMarkedHistoryWeight
  refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ => mul_nonneg ?_ ?_)
  · unfold interfacePositiveMarkWeight
    have := Real.one_le_exp (abs_nonneg (contactActivity F β w x))
    linarith
  · unfold interfacePerturbedMarkIndicator contactIndicator
    split_ifs <;> norm_num

theorem interfacePerturbedMarkedStateWeight_empty :
    interfacePerturbedMarkedStateWeight F w change β ref energy (∅, ∅) = 1 := by
  simp [interfacePerturbedMarkedStateWeight, interfacePerturbedPositiveMarkedHistoryWeight]

/-- The normalizer of the marked states in the cutoffs is at least one (the empty state has weight
one) and in particular positive. -/
theorem interfacePerturbedMarkedState_normalizer_pos (compatible : α → α → Prop)
    (groups : Finset α) (marks : Finset (F.Label w))
    [Fintype (InterfacePerturbedMarkedState F w compatible groups marks)] :
    0 < ∑ s : InterfacePerturbedMarkedState F w compatible groups marks,
      interfacePerturbedMarkedStateWeight F w change β ref energy s.1 := by
  let e : InterfacePerturbedMarkedState F w compatible groups marks :=
    ⟨(∅, ∅), by simp, by simp, by simp⟩
  have h := Finset.single_le_sum (f := fun s : InterfacePerturbedMarkedState F w compatible groups
      marks => interfacePerturbedMarkedStateWeight F w change β ref energy s.1)
    (fun s _ => interfacePerturbedMarkedStateWeight_nonneg F w change β ref energy s.1)
    (Finset.mem_univ e)
  have h1 : interfacePerturbedMarkedStateWeight F w change β ref energy e.1 = 1 :=
    interfacePerturbedMarkedStateWeight_empty F w change β ref energy
  linarith

/-- For every event on the observed group lists, the difference of its probabilities under the
normalized full and restricted marked laws is at most the normalized exceptional pair mass
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). The switch is the `Equiv` of the product of the two state spaces induced by
`interfacePerturbedPairSwitchOn`; the bad event is `interfacePerturbedSwitchExceptional`. -/
theorem interfacePerturbedMarkedEventDifference_le (hSym : Std.Symm compatible)
    (groups restricted : Finset α) (marks retained : Finset (F.Label w))
    (hg : restricted ⊆ groups) (hm : retained ⊆ marks)
    [Fintype (InterfacePerturbedMarkedState F w compatible groups marks)]
    [Fintype (InterfacePerturbedMarkedState F w compatible restricted retained)]
    (E : Finset α → Prop) :
    let Z₁ := ∑ s : InterfacePerturbedMarkedState F w compatible groups marks,
      interfacePerturbedMarkedStateWeight F w change β ref energy s.1
    let Z₂ := ∑ s : InterfacePerturbedMarkedState F w compatible restricted retained,
      interfacePerturbedMarkedStateWeight F w change β ref energy s.1
    |(∑ s : InterfacePerturbedMarkedState F w compatible groups marks,
        if E (s.1.1.filter observed)
        then interfacePerturbedMarkedStateWeight F w change β ref energy s.1 / Z₁ else 0) -
      (∑ s : InterfacePerturbedMarkedState F w compatible restricted retained,
        if E (s.1.1.filter observed)
        then interfacePerturbedMarkedStateWeight F w change β ref energy s.1 / Z₂ else 0)| ≤
      ∑ ω : InterfacePerturbedMarkedState F w compatible groups marks ×
          InterfacePerturbedMarkedState F w compatible restricted retained,
        if interfacePerturbedSwitchExceptional F w compatible change ω.1.1.1 ω.2.1.1
            ω.1.1.2 ω.2.1.2 observed restricted retained
        then interfacePerturbedMarkedStateWeight F w change β ref energy ω.1.1 / Z₁ *
          (interfacePerturbedMarkedStateWeight F w change β ref energy ω.2.1 / Z₂) else 0 := by
  intro Z₁ Z₂
  have hZ₁ : 0 < Z₁ := interfacePerturbedMarkedState_normalizer_pos F w change β ref energy
    compatible groups marks
  have hZ₂ : 0 < Z₂ := interfacePerturbedMarkedState_normalizer_pos F w change β ref energy
    compatible restricted retained
  let e := interfacePerturbedMarkedPairEquiv F w compatible groups restricted marks retained
  let allowed := interfacePerturbedAllowedPair F w compatible groups restricted marks retained
  let sw := interfacePerturbedPairSwitchOn F w compatible change observed allowed
  let swap := (e.trans sw).trans e.symm
  let wt := interfacePerturbedMarkedStateWeight F w change β ref energy
  have hq (ω) : (swap ω).1.1.1 = ((sw (e ω)).1).1.1 ∧ (swap ω).1.1.2 = ((sw (e ω)).1).1.2 ∧
      (swap ω).2.1.1 = ((sw (e ω)).1).2.1 ∧ (swap ω).2.1.2 = ((sw (e ω)).1).2.2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  refine interfacePerturbedFiniteEventDifference_le_of_switch
    (fun s => wt s.1 / Z₁) (fun s => wt s.1 / Z₂)
    (fun s => s.1.1.filter observed) (fun s => s.1.1.filter observed)
    (fun s => div_nonneg (interfacePerturbedMarkedStateWeight_nonneg F w change β ref energy _) hZ₁.le)
    (fun s => div_nonneg (interfacePerturbedMarkedStateWeight_nonneg F w change β ref energy _) hZ₂.le)
    (by rw [← Finset.sum_div]; exact div_self hZ₁.ne')
    (by rw [← Finset.sum_div]; exact div_self hZ₂.ne')
    swap (fun ω => interfacePerturbedSwitchExceptional F w compatible change ω.1.1.1 ω.2.1.1
      ω.1.1.2 ω.2.1.2 observed restricted retained) ?_ ?_ ?_ E
  · intro ω
    have h := interfacePerturbedPairSwitchOn_weight F w compatible change observed β ref energy
      allowed (e ω)
    obtain ⟨h1, h2, h3, h4⟩ := hq ω
    change wt ((swap ω).1.1) / Z₁ * (wt ((swap ω).2.1) / Z₂) = wt ω.1.1 / Z₁ * (wt ω.2.1 / Z₂)
    have : wt (swap ω).1.1 * wt (swap ω).2.1 = wt ω.1.1 * wt ω.2.1 := by
      have h' : wt (((sw (e ω)).1).1) * wt (((sw (e ω)).1).2) =
          wt ((e ω).1).1 * wt ((e ω).1).2 := h
      rw [show (swap ω).1.1 = ((sw (e ω)).1).1 from Prod.ext h1 h2,
        show (swap ω).2.1 = ((sw (e ω)).1).2 from Prod.ext h3 h4]
      exact h'
    field_simp
    linarith
  · intro ω
    obtain ⟨h1, h2, h3, h4⟩ := hq ω
    have hallow := interfacePerturbedPairSwitch_allowed_iff_not_exceptional F w compatible change
      observed hSym groups restricted marks retained hg hm (e ω).1 (e ω).2
    have hallow' := interfacePerturbedPairSwitch_allowed_iff_not_exceptional F w compatible change
      observed hSym groups restricted marks retained hg hm (sw (e ω)).1 (sw (e ω)).2
    have hiff := interfacePerturbedPairSwitchOn_allowed_iff F w compatible change observed
      allowed (e ω)
    change interfacePerturbedSwitchExceptional F w compatible change (swap ω).1.1.1 (swap ω).2.1.1
      (swap ω).1.1.2 (swap ω).2.1.2 observed restricted retained ↔
      interfacePerturbedSwitchExceptional F w compatible change ω.1.1.1 ω.2.1.1
        ω.1.1.2 ω.2.1.2 observed restricted retained
    rw [h1, h2, h3, h4]
    exact not_iff_not.mp (hallow'.symm.trans (hiff.trans hallow))
  · intro ω hgood
    obtain ⟨h1, h2, h3, h4⟩ := hq ω
    have hallow := interfacePerturbedPairSwitch_allowed_iff_not_exceptional F w compatible change
      observed hSym groups restricted marks retained hg hm (e ω).1 (e ω).2
    have hp : allowed (interfacePerturbedPairSwitch F w compatible change observed (e ω).1) :=
      hallow.mpr hgood
    obtain ⟨o1, o2⟩ := interfacePerturbedPairSwitchOn_observations_of_allowed F w compatible
      change observed allowed (e ω) hp
    refine ⟨?_, ?_⟩
    · change (swap ω).1.1.1.filter observed = ω.2.1.1.filter observed
      rw [h1]
      exact o1
    · change (swap ω).2.1.1.filter observed = ω.1.1.1.filter observed
      rw [h3]
      exact o2

/-- The covariance connection is invariant under the pair switch: the switch preserves the union
graph on which the selection is computed. -/
theorem interfacePerturbedCovarianceConnection_pairSwitch (observed₂ : α → Prop)
    (p : InterfacePerturbedMarkedPair α (F.Label w)) :
    interfacePerturbedCovarianceConnection F w compatible change
        (interfacePerturbedPairSwitch F w compatible change observed p).1.1
        (interfacePerturbedPairSwitch F w compatible change observed p).2.1
        (interfacePerturbedPairSwitch F w compatible change observed p).1.2
        (interfacePerturbedPairSwitch F w compatible change observed p).2.2 observed observed₂ ↔
      interfacePerturbedCovarianceConnection F w compatible change p.1.1 p.2.1 p.1.2 p.2.2
        observed observed₂ := by
  let move := interfacePerturbedSwitchSelection F w compatible change
    (p.1.1 ∪ p.2.1) (p.1.2 ∪ p.2.2) observed
  have hg : (interfacePerturbedSwitch (fun x => move (.inl x)) p.1.1 p.2.1) ∪
      (interfacePerturbedSwitch (fun x => move (.inl x)) p.2.1 p.1.1) = p.1.1 ∪ p.2.1 :=
    interfacePerturbedSwitch_union _ _ _
  have hm : (interfacePerturbedSwitch (fun x => move (.inr x)) p.1.2 p.2.2) ∪
      (interfacePerturbedSwitch (fun x => move (.inr x)) p.2.2 p.1.2) = p.1.2 ∪ p.2.2 :=
    interfacePerturbedSwitch_union _ _ _
  unfold interfacePerturbedCovarianceConnection interfacePerturbedPairSwitch
  dsimp only
  rw [hg, hm]

variable (observed₂ : α → Prop)

/-- Covariance of two bounded observables of the observed group lists, in two independent copies of
the normalized marked law, is bounded by the normalized connection mass (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the
switch exchanges the first observation and fixes the second off the covariance connection. -/
theorem interfacePerturbedMarkedCovariance_le (hSym : Std.Symm compatible)
    (groups : Finset α) (marks : Finset (F.Label w))
    [Fintype (InterfacePerturbedMarkedState F w compatible groups marks)]
    (F' G' : Finset α → ℝ) (pF pG : ℝ) (hF : ∀ S, |F' S| ≤ pF) (hG : ∀ S, |G' S| ≤ pG) :
    let Z := ∑ s : InterfacePerturbedMarkedState F w compatible groups marks,
      interfacePerturbedMarkedStateWeight F w change β ref energy s.1
    let pr (s : InterfacePerturbedMarkedState F w compatible groups marks) :=
      interfacePerturbedMarkedStateWeight F w change β ref energy s.1 / Z
    |(∑ s, pr s * (F' (s.1.1.filter observed) * G' (s.1.1.filter observed₂))) -
      (∑ s, pr s * F' (s.1.1.filter observed)) * (∑ s, pr s * G' (s.1.1.filter observed₂))| ≤
      (2 * pF * pG) * ∑ ω : InterfacePerturbedMarkedState F w compatible groups marks ×
          InterfacePerturbedMarkedState F w compatible groups marks,
        if interfacePerturbedCovarianceConnection F w compatible change ω.1.1.1 ω.2.1.1
            ω.1.1.2 ω.2.1.2 observed observed₂
        then pr ω.1 * pr ω.2 else 0 := by
  intro Z pr
  have hZ : 0 < Z := interfacePerturbedMarkedState_normalizer_pos F w change β ref energy
    compatible groups marks
  let e := interfacePerturbedMarkedPairEquiv F w compatible groups groups marks marks
  let allowed := interfacePerturbedAllowedPair F w compatible groups groups marks marks
  let sw := interfacePerturbedPairSwitchOn F w compatible change observed allowed
  let swap := (e.trans sw).trans e.symm
  let wt := interfacePerturbedMarkedStateWeight F w change β ref energy
  have hq (ω) : (swap ω).1.1.1 = ((sw (e ω)).1).1.1 ∧ (swap ω).1.1.2 = ((sw (e ω)).1).1.2 ∧
      (swap ω).2.1.1 = ((sw (e ω)).1).2.1 ∧ (swap ω).2.1.2 = ((sw (e ω)).1).2.2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hallowed (ω) : allowed (interfacePerturbedPairSwitch F w compatible change observed (e ω).1) :=
    (interfacePerturbedPairSwitch_allowed_iff_not_exceptional F w compatible change observed hSym
      groups groups marks marks subset_rfl subset_rfl (e ω).1 (e ω).2).mpr (by
      rintro (⟨g, hgl, _, hbad⟩ | ⟨x, hxl, _, hbad⟩)
      · exact hbad (ω.1.2.1 hgl)
      · exact hbad (ω.1.2.2.1 hxl))
  have hsw (ω) : (sw (e ω)).1 = interfacePerturbedPairSwitch F w compatible change observed (e ω).1 :=
    interfacePerturbedPairSwitchOn_apply_of_allowed F w compatible change observed allowed (e ω)
      (hallowed ω)
  refine interfacePerturbedFiniteCovariance_le_of_switch pr
    (fun s => F' (s.1.1.filter observed)) (fun s => G' (s.1.1.filter observed₂)) pF pG
    (fun s => div_nonneg (interfacePerturbedMarkedStateWeight_nonneg F w change β ref energy _) hZ.le)
    (by rw [← Finset.sum_div]; exact div_self hZ.ne')
    (fun s => hF _) (fun s => hG _) swap
    (fun ω => interfacePerturbedCovarianceConnection F w compatible change ω.1.1.1 ω.2.1.1
      ω.1.1.2 ω.2.1.2 observed observed₂) ?_ ?_ ?_
  · intro ω
    have h := interfacePerturbedPairSwitchOn_weight F w compatible change observed β ref energy
      allowed (e ω)
    obtain ⟨h1, h2, h3, h4⟩ := hq ω
    change wt ((swap ω).1.1) / Z * (wt ((swap ω).2.1) / Z) = wt ω.1.1 / Z * (wt ω.2.1 / Z)
    have : wt (swap ω).1.1 * wt (swap ω).2.1 = wt ω.1.1 * wt ω.2.1 := by
      have h' : wt (((sw (e ω)).1).1) * wt (((sw (e ω)).1).2) =
          wt ((e ω).1).1 * wt ((e ω).1).2 := h
      rw [show (swap ω).1.1 = ((sw (e ω)).1).1 from Prod.ext h1 h2,
        show (swap ω).2.1 = ((sw (e ω)).1).2 from Prod.ext h3 h4]
      exact h'
    field_simp
    linarith
  · intro ω
    obtain ⟨h1, h2, h3, h4⟩ := hq ω
    change interfacePerturbedCovarianceConnection F w compatible change (swap ω).1.1.1
      (swap ω).2.1.1 (swap ω).1.1.2 (swap ω).2.1.2 observed observed₂ ↔
      interfacePerturbedCovarianceConnection F w compatible change ω.1.1.1 ω.2.1.1
        ω.1.1.2 ω.2.1.2 observed observed₂
    rw [h1, h2, h3, h4, hsw ω]
    exact interfacePerturbedCovarianceConnection_pairSwitch F w compatible change observed
      observed₂ (e ω).1
  · intro ω hgood
    obtain ⟨h1, h2, h3, h4⟩ := hq ω
    have hp := hallowed ω
    obtain ⟨o1, o2⟩ := interfacePerturbedPairSwitchOn_observations_of_allowed F w compatible
      change observed allowed (e ω) hp
    have hno := interfacePerturbedSwitch_secondObservation_of_no_connection F w compatible change
      ω.1.1.1 ω.2.1.1 ω.1.1.2 ω.2.1.2 observed observed₂ hgood
    refine ⟨?_, ?_, ?_, ?_⟩
    · change F' ((swap ω).1.1.1.filter observed) = F' (ω.2.1.1.filter observed)
      rw [h1]; exact congrArg F' o1
    · change F' ((swap ω).2.1.1.filter observed) = F' (ω.1.1.1.filter observed)
      rw [h3]; exact congrArg F' o2
    · change G' ((swap ω).1.1.1.filter observed₂) = G' (ω.1.1.1.filter observed₂)
      rw [h1, hsw ω]
      exact congrArg G' hno.1
    · change G' ((swap ω).2.1.1.filter observed₂) = G' (ω.2.1.1.filter observed₂)
      rw [h3, hsw ω]
      exact congrArg G' hno.2

end
end TiltedIsing.Impl.Interface

/-!
## Statement — finite marked switching (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`])

* `InterfacePerturbedMarkedState groups marks`: pairs `(G, M)` of a compatible list of groups
  inside the finite list `groups` and a set of contact labels inside `marks` (the finite-list
  truncation of the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]).
* `interfacePerturbedMarkedPairEquiv`: the product of the full and the restricted state spaces is
  equivalent to the allowed pair space of `InterfacePerturbedReconstructionCutoffSwitch`; composed
  with `interfacePerturbedPairSwitchOn` it is the switch `Equiv` on the product (marked switching,
  the proof of Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]).
* `interfacePerturbedMarkedEventDifference_le` (PROVEN, axioms `[propext, Classical.choice,
  Quot.sound]`): for every event `E` on observed group lists, the difference of its probability
  under the normalized full marked law and under the normalized restricted marked law is at most the
  normalized mass of the pairs on which `interfacePerturbedSwitchExceptional` holds (an observed
  component reaches a group or mark forbidden in the restricted copy). Premises: `Std.Symm
  compatible` and `restricted ⊆ groups`, `retained ⊆ marks` (the restricted cutoffs lie inside the
  full ones, as in the source). Weights are the positive marked weights of
  `interfacePerturbedPositiveMarkedHistoryWeight` (nonnegative, empty state of weight one).
* `interfacePerturbedMarkedCovariance_le` (PROVEN): for two copies of the normalized marked law and
  bounded observables `F'` of the groups seen from `observed` and `G'` of the groups seen from
  `observed₂`, the covariance is at most `2‖F'‖‖G'‖` times the mass of pairs with
  `interfacePerturbedCovarianceConnection` (a component of the first window meets the second).
  Its invariance under the switch is `interfacePerturbedCovarianceConnection_pairSwitch`.
NOT proved here: the exceptional/connection mass bound (the `hmass` of the exhaustion theorems), the
identification of the finite marked laws with the complete and restricted history laws, and their
exhaustion limits.
-/
