-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedSpecifiedObjects
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # The pair law of two finite marked states and the envelopes of specified objects

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the two independent normalized marked laws
of a full and a restricted cutoff form a pair law on a finite set; the probability that specified
groups and marks of both copies are present is at most the product of the two single-copy
envelopes of `InterfaceMarkedSpecifiedObjects`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open scoped Classical ENNReal
noncomputable section

variable {α : Type*} [DecidableEq α] {C₀ : ℕ} (U : InterfacePerturbation C₀)
  (w : Option U.family.Sector) (compatible : α → α → Prop)
  (change : α → Finset (U.family.Plaquette w)) (β : ℝ)
  (ref : Finset (U.family.Plaquette w)) (energy : α → ℝ)
  (groups restricted : Finset α) (marks retained : Finset (U.family.Label w))
  [Fintype (InterfacePerturbedMarkedState U.family w compatible groups marks)]
  [Fintype (InterfacePerturbedMarkedState U.family w compatible restricted retained)]

/-- The normalizer of the marked states of a cutoff. -/
def interfacePerturbedMarkedNormalizer (G : Finset α) (J : Finset (U.family.Label w))
    [Fintype (InterfacePerturbedMarkedState U.family w compatible G J)] : ℝ :=
  ∑ s : InterfacePerturbedMarkedState U.family w compatible G J,
    interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1

/-- The product law of a full and a restricted marked state (both normalized). -/
def interfacePerturbedPairProbability
    (ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible restricted retained) : ℝ :=
  interfacePerturbedMarkedStateWeight U.family w change β ref energy ω.1.1 /
      interfacePerturbedMarkedNormalizer U w compatible change β ref energy groups marks *
    (interfacePerturbedMarkedStateWeight U.family w change β ref energy ω.2.1 /
      interfacePerturbedMarkedNormalizer U w compatible change β ref energy restricted retained)

theorem interfacePerturbedPairProbability_nonneg
    (ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible restricted retained) :
    0 ≤ interfacePerturbedPairProbability U w compatible change β ref energy groups restricted
      marks retained ω := by
  unfold interfacePerturbedPairProbability
  have h₁ := interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy
    compatible groups marks
  have h₂ := interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy
    compatible restricted retained
  exact mul_nonneg (div_nonneg (interfacePerturbedMarkedStateWeight_nonneg U.family w change β ref
    energy _) h₁.le) (div_nonneg (interfacePerturbedMarkedStateWeight_nonneg U.family w change β
    ref energy _) h₂.le)

theorem interfacePerturbedPairProbability_sum :
    ∑ ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible restricted retained,
      interfacePerturbedPairProbability U w compatible change β ref energy groups restricted
        marks retained ω = 1 := by
  have h₁ := interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy
    compatible groups marks
  have h₂ := interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy
    compatible restricted retained
  unfold interfacePerturbedPairProbability
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have e₁ : (∑ x : InterfacePerturbedMarkedState U.family w compatible groups marks,
      interfacePerturbedMarkedStateWeight U.family w change β ref energy x.1 /
        interfacePerturbedMarkedNormalizer U w compatible change β ref energy groups marks) = 1 := by
    rw [← Finset.sum_div]
    exact div_self h₁.ne'
  have e₂ : (∑ x : InterfacePerturbedMarkedState U.family w compatible restricted retained,
      interfacePerturbedMarkedStateWeight U.family w change β ref energy x.1 /
        interfacePerturbedMarkedNormalizer U w compatible change β ref energy restricted retained)
        = 1 := by
    rw [← Finset.sum_div]
    exact div_self h₂.ne'
  rw [e₁, e₂, one_mul]

/-- The exceptional pair mass of the cutoff: the pair-law mass of the pairs on which the switch
selects a forbidden object (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedPairMass (observed : α → Prop) : ℝ :=
  ∑ ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
      InterfacePerturbedMarkedState U.family w compatible restricted retained,
    if interfacePerturbedSwitchExceptional U.family w compatible change ω.1.1.1 ω.2.1.1
        ω.1.1.2 ω.2.1.2 observed restricted retained
    then interfacePerturbedPairProbability U w compatible change β ref energy groups restricted
      marks retained ω else 0

/-- The single-copy envelope for specified groups `S` and marks `Mk`, normalized
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfacePerturbedMarkedProbability_specified_le (hβ : U.threshold ≤ β)
    (L : Finset α) (J : Finset (U.family.Label w)) (S : Finset α)
    (Mk : Finset (U.family.Label w)) (pat : α → ℕ)
    (hchange : ∀ g ∈ S, ((change g).card : ℝ) ≤ 2 * (pat g : ℝ) + energy g)
    [Fintype (InterfacePerturbedMarkedState U.family w compatible L J)] :
    (∑ s : InterfacePerturbedMarkedState U.family w compatible L J,
        if S ⊆ s.1.1 ∧ Mk ⊆ s.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 /
            interfacePerturbedMarkedNormalizer U w compatible change β ref energy L J else 0) ≤
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * (∑ g ∈ S, (pat g : ℝ)) -
          (β - U.normC * Real.exp (-U.normc * β)) * ∑ g ∈ S, energy g) *
        ∏ x ∈ Mk, interfacePositiveMarkWeight U.family β w x := by
  have hZ := interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy
    compatible L J
  have h := interfacePerturbedMarkedState_specified_le U w compatible change β ref energy hβ L J S
    Mk pat hchange
  have hsum : (∑ s : InterfacePerturbedMarkedState U.family w compatible L J,
        if S ⊆ s.1.1 ∧ Mk ⊆ s.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 /
            interfacePerturbedMarkedNormalizer U w compatible change β ref energy L J else 0) =
      (∑ s : InterfacePerturbedMarkedState U.family w compatible L J,
        if S ⊆ s.1.1 ∧ Mk ⊆ s.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 else 0) /
        interfacePerturbedMarkedNormalizer U w compatible change β ref energy L J := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hZ' : 0 < interfacePerturbedMarkedNormalizer U w compatible change β ref energy L J := hZ
  rw [hsum, div_le_iff₀ hZ']
  exact h

/-- **The probability envelope of the specified objects of both copies** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the pair-law mass of the pairs whose full copy contains `(S₁, M₁)` and whose
restricted copy contains `(S₂, M₂)` is at most the product of the two single-copy envelopes. -/
theorem interfacePerturbedPairProbability_occurs_le (hβ : U.threshold ≤ β) (pat : α → ℕ)
    (S₁ S₂ : Finset α) (M₁ M₂ : Finset (U.family.Label w))
    (hchange₁ : ∀ g ∈ S₁, ((change g).card : ℝ) ≤ 2 * (pat g : ℝ) + energy g)
    (hchange₂ : ∀ g ∈ S₂, ((change g).card : ℝ) ≤ 2 * (pat g : ℝ) + energy g) :
    (∑ ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
        InterfacePerturbedMarkedState U.family w compatible restricted retained,
      if (S₁ ⊆ ω.1.1.1 ∧ M₁ ⊆ ω.1.1.2) ∧ (S₂ ⊆ ω.2.1.1 ∧ M₂ ⊆ ω.2.1.2) then
        interfacePerturbedPairProbability U w compatible change β ref energy groups restricted
          marks retained ω else 0) ≤
      Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
          ((∑ g ∈ S₁, (pat g : ℝ)) + ∑ g ∈ S₂, (pat g : ℝ)) -
        (β - U.normC * Real.exp (-U.normc * β)) *
          ((∑ g ∈ S₁, energy g) + ∑ g ∈ S₂, energy g)) *
        ((∏ x ∈ M₁, interfacePositiveMarkWeight U.family β w x) *
          ∏ x ∈ M₂, interfacePositiveMarkWeight U.family β w x) := by
  have e₁ := interfacePerturbedMarkedProbability_specified_le U w compatible change β ref energy
    hβ groups marks S₁ M₁ pat hchange₁
  have e₂ := interfacePerturbedMarkedProbability_specified_le U w compatible change β ref energy
    hβ restricted retained S₂ M₂ pat hchange₂
  have hprod : (∑ ω : InterfacePerturbedMarkedState U.family w compatible groups marks ×
        InterfacePerturbedMarkedState U.family w compatible restricted retained,
      if (S₁ ⊆ ω.1.1.1 ∧ M₁ ⊆ ω.1.1.2) ∧ (S₂ ⊆ ω.2.1.1 ∧ M₂ ⊆ ω.2.1.2) then
        interfacePerturbedPairProbability U w compatible change β ref energy groups restricted
          marks retained ω else 0) =
      (∑ s : InterfacePerturbedMarkedState U.family w compatible groups marks,
        if S₁ ⊆ s.1.1 ∧ M₁ ⊆ s.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 /
            interfacePerturbedMarkedNormalizer U w compatible change β ref energy groups marks
          else 0) *
      (∑ t : InterfacePerturbedMarkedState U.family w compatible restricted retained,
        if S₂ ⊆ t.1.1 ∧ M₂ ⊆ t.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy t.1 /
            interfacePerturbedMarkedNormalizer U w compatible change β ref energy restricted
              retained else 0) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    unfold interfacePerturbedPairProbability
    by_cases h₁ : S₁ ⊆ s.1.1 ∧ M₁ ⊆ s.1.2 <;> by_cases h₂ : S₂ ⊆ t.1.1 ∧ M₂ ⊆ t.1.2 <;>
      simp [h₁, h₂]
  rw [hprod]
  have hn₁ : 0 ≤ ∑ s : InterfacePerturbedMarkedState U.family w compatible groups marks,
        if S₁ ⊆ s.1.1 ∧ M₁ ⊆ s.1.2 then
          interfacePerturbedMarkedStateWeight U.family w change β ref energy s.1 /
            interfacePerturbedMarkedNormalizer U w compatible change β ref energy groups marks
          else 0 := by
    refine Finset.sum_nonneg fun s _ => ?_
    split_ifs
    · exact div_nonneg (interfacePerturbedMarkedStateWeight_nonneg U.family w change β ref energy _)
        (interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy compatible
          groups marks).le
    · exact le_rfl
  refine (mul_le_mul e₁ e₂ ?_ ?_).trans_eq ?_
  · refine Finset.sum_nonneg fun t _ => ?_
    split_ifs
    · exact div_nonneg (interfacePerturbedMarkedStateWeight_nonneg U.family w change β ref energy _)
        (interfacePerturbedMarkedState_normalizer_pos U.family w change β ref energy compatible
          restricted retained).le
    · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun x _ =>
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _)))
  · have hexp : Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) *
          ((∑ g ∈ S₁, (pat g : ℝ)) + ∑ g ∈ S₂, (pat g : ℝ)) -
        (β - U.normC * Real.exp (-U.normc * β)) *
          ((∑ g ∈ S₁, energy g) + ∑ g ∈ S₂, energy g)) =
        Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * (∑ g ∈ S₁, (pat g : ℝ)) -
          (β - U.normC * Real.exp (-U.normc * β)) * ∑ g ∈ S₁, energy g) *
        Real.exp (2 * (U.normC * Real.exp (-U.normc * β)) * (∑ g ∈ S₂, (pat g : ℝ)) -
          (β - U.normC * Real.exp (-U.normc * β)) * ∑ g ∈ S₂, energy g) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring

end
end TiltedIsing.Impl.Interface
