-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport
import TiltedIsing.Impl.Interface.InterfacePerturbedAbsoluteHistoryMobius

/-! # A contact label sees at most one auxiliary block per carrier plaquette -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

/-- The actual expanded blocks whose isolated changes meet the carrier of a contact label,
with the change read on the sector's own cylinder (the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
def auxiliaryContactingBlocks (x : U.family.Label (some s)) :
    Finset (Finset (AuxiliaryHistoryBaseComponent X)) :=
  (auxiliaryHistoryExpandedComponents X).filter fun K =>
    ∃ p ∈ U.family.carrier (some s) x, U.auxiliaryPlaquetteEquiv s p ∈
      (auxiliaryInterfacePlaquettes (U.sectorEquiv s)
        (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆
        auxiliaryInterfacePlaquettes (U.sectorEquiv s) (auxiliaryReference (U.sectorEquiv s)))

/-- The number of actual expanded blocks touching a label is bounded by its contact mass.
Each block consumes a distinct carrier plaquette of that label. -/
theorem auxiliaryContactingBlocks_card_le_mass (x : U.family.Label (some s)) :
    (auxiliaryContactingBlocks U s X x).card ≤ C₀ * U.family.mass (some s) x := by
  let C := U.family.carrier (some s) x
  let changed := fun K : Finset (AuxiliaryHistoryBaseComponent X) =>
    C.filter fun p => U.auxiliaryPlaquetteEquiv s p ∈
      (auxiliaryInterfacePlaquettes (U.sectorEquiv s)
        (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆
        auxiliaryInterfacePlaquettes (U.sectorEquiv s) (auxiliaryReference (U.sectorEquiv s)))
  haveI : Nonempty (U.family.Plaquette (some s)) := by
    obtain ⟨p, _⟩ := U.family.carrier_nonempty (some s) x
    exact ⟨p⟩
  refine (interfacePerturbedContactingComponents_card_le_contactCarrier
    (auxiliaryContactingBlocks U s X x) changed C ?_ ?_).trans (U.family.carrier_size_le _ x)
  · intro K hK K' hK' hne
    have hd := auxiliaryRestrictedInterface_changes_disjoint X
      (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hK').1 hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hp').2
  · intro K hK
    obtain ⟨p, hpC, hp⟩ := (Finset.mem_filter.mp hK).2
    exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hpC, hp⟩, hpC⟩⟩

end
end TiltedIsing.Impl.Interface
