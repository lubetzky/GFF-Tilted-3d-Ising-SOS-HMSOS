-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapWeight
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapReference

/-! # Contact carriers under the planar reference swap

Agreement of the two references on the endpoints of a contact carrier transports
its contact predicate through all three stages (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- The swapped interface agrees at each cube where the references agree. -/
theorem interfacePlanarSwap_equiv_spin_eq_of_reference_eq
    (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P) (c : Cube) (hc : φ.spin c = ψ.spin c) :
    (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.interface.1 c = H.1.interface.1 c := by
  change planarHistory_rebaseSpin 2 H.1.interface.1 H.1.lower.finalState.1
    (H.1.lower.rebaseFinal ψ) c = H.1.interface.1 c
  apply planarHistory_rebaseSpin_eq_of_reference_eq
  exact interfacePlanarSwap_lowerFinal_eq_of_reference_eq H.1.lower c hc

/-- Contact indicators agree when reference spins agree on both endpoints of every
plaquette in the label's carrier. -/
theorem interfacePlanarSwap_contactIndicators_of_reference_agreement
    {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P) (x : U.family.Label none)
    (h : ∀ p ∈ U.family.carrier none x,
      let b := U.family.planarPlaquetteEquiv p
      φ.spin b.1 = ψ.spin b.1 ∧
        φ.spin (b.1 + TiltedIsing.unitVec b.2) = ψ.spin (b.1 + TiltedIsing.unitVec b.2)) :
    contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family
      (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.interface.1) -
      contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family ψ.spin) =
    contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family H.1.interface.1) -
      contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family φ.spin) := by
  have hp : ∀ p ∈ U.family.carrier none x,
      (p ∈ interfacePerturbedPlanarContactFaces U.family
        (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.interface.1 ↔
       p ∈ interfacePerturbedPlanarContactFaces U.family H.1.interface.1) ∧
      (p ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin ↔
       p ∈ interfacePerturbedPlanarContactFaces U.family φ.spin) := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := h p hp
    simp only [interfacePerturbedPlanarContactFaces, Set.mem_ofPred_eq]
    rw [interfacePlanarSwap_equiv_spin_eq_of_reference_eq φ ψ P hφP hψP H _ h₁,
      interfacePlanarSwap_equiv_spin_eq_of_reference_eq φ ψ P hφP hψP H _ h₂, ← h₁, ← h₂]
    exact ⟨Iff.rfl, Iff.rfl⟩
  unfold contactSetIndicator
  have hI : (∃ p, p ∈ interfacePerturbedPlanarContactFaces U.family
      (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.interface.1 ∧ p ∈ U.family.carrier none x) ↔
      (∃ p, p ∈ interfacePerturbedPlanarContactFaces U.family H.1.interface.1 ∧ p ∈ U.family.carrier none x) := by
    constructor <;> rintro ⟨p, ha, hb⟩
    · exact ⟨p, (hp p hb).1.mp ha, hb⟩
    · exact ⟨p, (hp p hb).1.mpr ha, hb⟩
  have hR : (∃ p, p ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin ∧ p ∈ U.family.carrier none x) ↔
      (∃ p, p ∈ interfacePerturbedPlanarContactFaces U.family φ.spin ∧ p ∈ U.family.carrier none x) := by
    constructor <;> rintro ⟨p, ha, hb⟩
    · exact ⟨p, (hp p hb).2.mp ha, hb⟩
    · exact ⟨p, (hp p hb).2.mpr ha, hb⟩
  rw [propext hI, propext hR]

/-- The full planar weight is preserved when retained carriers have common
reference spins at their plaquette endpoints. -/
theorem interfacePlanarSwap_weight_eq_of_reference_agreement
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (keep : U.family.Label none → Prop)
    (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin) (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P)
    (h : ∀ x, keep x → ∀ p ∈ U.family.carrier none x,
      let b := U.family.planarPlaquetteEquiv p
      φ.spin b.1 = ψ.spin b.1 ∧
        φ.spin (b.1 + TiltedIsing.unitVec b.2) = ψ.spin (b.1 + TiltedIsing.unitVec b.2)) :
    interfacePerturbedPlanarHistoryWeight U β keep
      (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1 =
      interfacePerturbedPlanarHistoryWeight U β keep H.1 := by
  apply interfacePlanarSwap_weight_eq_of_contactIndicators
  intro x hx
  exact interfacePlanarSwap_contactIndicators_of_reference_agreement U φ ψ P hφP hψP H x (h x hx)

end
end TiltedIsing.Impl.Interface
