-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInteraction
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryContactCount
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteUnion

/-! # The auxiliary interaction-mark localization and its Möbius bound

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

local notation "S" => U.sectorEquiv s
local notation "Blocks" => auxiliaryHistoryExpandedComponents X

private theorem auxiliaryBlockContactFaces_mem
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (J : Finset (Finset (AuxiliaryHistoryBaseComponent X))) (p : U.family.Plaquette (some s)) :
    p ∈ auxiliaryBlockContactFaces U s X J ↔
      U.auxiliaryPlaquetteEquiv s p ∈ auxiliaryInterfacePlaquettes S
        (cylInterfaceRestrictedInterface X.history fun B => ∃ K ∈ J, B ∈ K) := by
  rw [← Finset.mem_coe, auxiliaryBlockContactFaces,
    coe_interfacePerturbedContactFaces U s _
      (auxiliaryRestrictedInterface_plaquettes_finite hS X _)]
  constructor
  · rintro ⟨q, hq, he⟩
    rwa [← he, Equiv.apply_symm_apply]
  · intro hp
    exact ⟨_, hp, (U.auxiliaryPlaquetteEquiv s).symm_apply_apply p⟩

/-- A block whose isolated changes miss the label's carrier never affects that label's contact
indicator when adjoined to a selection of actual auxiliary blocks. -/
theorem auxiliaryBlockContact_insert_of_irrelevant
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (x : U.family.Label (some s))
    {K : Finset (AuxiliaryHistoryBaseComponent X)}
    {J : Finset (Finset (AuxiliaryHistoryBaseComponent X))}
    (hK : K ∈ Blocks) (hJ : J ⊆ Blocks)
    (hn : K ∉ auxiliaryContactingBlocks U s X x) :
    auxiliaryBlockContact U s X x (insert K J) = auxiliaryBlockContact U s X x J := by
  have hchange (p : U.family.Plaquette (some s)) (hp : p ∈ U.family.carrier (some s) x) :
      p ∈ auxiliaryBlockContactFaces U s X (insert K J) ↔ p ∈ auxiliaryBlockContactFaces U s X J := by
    let q := U.auxiliaryPlaquetteEquiv s p
    have hK' : q ∉ (auxiliaryInterfacePlaquettes S
        (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆
        auxiliaryInterfacePlaquettes S (auxiliaryReference S)) := by
      intro hh
      exact hn (Finset.mem_filter.mpr ⟨hK, p, hp, hh⟩)
    have hI : insert K J ⊆ Blocks := Finset.insert_subset_iff.mpr ⟨hK, hJ⟩
    have he := (auxiliarySelected_plaquetteChange_iff X hS (insert K J) hI q).trans
      (Iff.trans (by
        simp only [Finset.mem_insert, exists_eq_or_imp, hK', false_or])
        (auxiliarySelected_plaquetteChange_iff X hS J hJ q).symm)
    rw [auxiliaryBlockContactFaces_mem U s X hS, auxiliaryBlockContactFaces_mem U s X hS]
    simp only [Set.mem_symmDiff] at he
    tauto
  have hex : (∃ p ∈ auxiliaryBlockContactFaces U s X (insert K J),
      p ∈ U.family.carrier (some s) x) ↔
      (∃ p ∈ auxiliaryBlockContactFaces U s X J, p ∈ U.family.carrier (some s) x) := by
    constructor
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, (hchange p hx).mp hp, hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨p, (hchange p hx).mpr hp, hx⟩
  simp only [auxiliaryBlockContact, hex]

/-- The auxiliary interaction coefficient vanishes if its required subfamily contains a block
that leaves the label's carrier unchanged. -/
theorem auxiliaryBlockMobius_eq_zero_of_irrelevant
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (x : U.family.Label (some s))
    {K : Finset (AuxiliaryHistoryBaseComponent X)}
    {J : Finset (Finset (AuxiliaryHistoryBaseComponent X))}
    (hK : K ∈ J) (hJ : J ⊆ Blocks)
    (hn : K ∉ auxiliaryContactingBlocks U s X x) :
    interfacePerturbedMobiusCoefficient (auxiliaryBlockContact U s X x) J = 0 := by
  apply interfacePerturbedMobiusCoefficient_eq_zero_of_irrelevant _ _ _ hK
  intro L hL
  exact auxiliaryBlockContact_insert_of_irrelevant U s X hS x (hJ hK)
    (hL.trans ((Finset.erase_subset _ _).trans hJ)) hn

/-- The sum of absolute auxiliary Möbius coefficients for a fixed label is at most
(3^{C_0m_X}) when the label sees a change, and zero when it sees none. -/
theorem auxiliaryBlockMobius_absSum_le
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2) (x : U.family.Label (some s)) :
    (∑ J ∈ (Blocks).powerset.erase ∅,
      Int.natAbs (interfacePerturbedMobiusCoefficient (auxiliaryBlockContact U s X x) J)) ≤
      if (auxiliaryContactingBlocks U s X x).Nonempty
      then 3 ^ (C₀ * U.family.mass (some s) x) else 0 := by
  let R := auxiliaryContactingBlocks U s X x
  have hsum := interfacePerturbedMobius_absSum_le_three_pow_sub_one_of_irrelevantOutside
    R Blocks (auxiliaryBlockContact U s X x) (Finset.filter_subset _ _)
    (fun J => by unfold auxiliaryBlockContact; split_ifs <;> simp)
    (fun K hK hn J hJ => auxiliaryBlockContact_insert_of_irrelevant U s X hS x
      hK (hJ.trans (Finset.erase_subset _ _)) hn)
  change _ ≤ if R.Nonempty then _ else _
  by_cases hR : R.Nonempty
  · rw [if_pos hR]
    exact hsum.trans ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide) (auxiliaryContactingBlocks_card_le_mass U s X x)))
  · rw [if_neg hR]
    rw [Finset.not_nonempty_iff_eq_empty.mp hR] at hsum
    simpa using hsum

end
end TiltedIsing.Impl.Interface
