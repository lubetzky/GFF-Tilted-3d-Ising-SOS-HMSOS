-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySelectedHistory
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInteraction
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteUnion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces

/-! # Auxiliary interaction coefficients from the isolated blocks

Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]. For each term of the finite Möbius sum, the contact
indicator reads the reference and the isolated histories in that term.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

local notation "S" => U.sectorEquiv s
local notation "ref" => auxiliaryReference S
local notation "Bₓ" => AuxiliaryHistoryBaseComponent X
local notation "Blocks" => auxiliaryHistoryExpandedComponents X
local notation "Face" => U.family.Plaquette (some s)

/-- Isolate an auxiliary block as an actual history and record the plaquettes
it changes on the common cylinder. -/
def auxiliaryIsolatedBlockChange (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2) (K : Finset Bₓ) :
    Finset Face :=
  interfacePerturbedContactFaces U s (auxiliaryRestrictedHistory X (· ∈ K) hS).history.interface ∆
    interfacePerturbedContactFaces U s ref

/-- A finite contact face is exactly its plaquette on the matching cylinder. -/
theorem auxiliaryContactFace_equiv_mem (σ : Cube → Bool)
    (hσ : (auxiliaryInterfacePlaquettes S σ).Finite) (p : Face) :
    p ∈ interfacePerturbedContactFaces U s σ ↔
      U.auxiliaryPlaquetteEquiv s p ∈ auxiliaryInterfacePlaquettes S σ := by
  rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s σ hσ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [Equiv.apply_symm_apply]
  · intro hp
    exact ⟨_, hp, (U.auxiliaryPlaquetteEquiv s).symm_apply_apply p⟩

/-- Exact toggling formula on the contact carrier. The selected-history
plaquettes are obtained from the reference by the isolated block changes. -/
theorem auxiliaryBlockContactFaces_eq_isolatedChanges (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (J : Finset (Finset Bₓ)) (hJ : J ⊆ Blocks) :
    auxiliaryBlockContactFaces U s X J =
      interfacePerturbedContactFaces U s ref ∆
        J.biUnion (auxiliaryIsolatedBlockChange U s X hS) := by
  let keep := fun B => ∃ K ∈ J, B ∈ K
  let ρ := cylInterfaceRestrictedInterface X.history keep
  have href (p : Face) := auxiliaryContactFace_equiv_mem U s ref
    (auxiliaryReference_plaquettes_finite S) p
  have hsel (p : Face) := auxiliaryContactFace_equiv_mem U s ρ
    (auxiliaryRestrictedInterface_plaquettes_finite hS X keep) p
  have hiso (K : Finset Bₓ) (p : Face) :
      p ∈ auxiliaryIsolatedBlockChange U s X hS K ↔
        U.auxiliaryPlaquetteEquiv s p ∈
          (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆
            auxiliaryInterfacePlaquettes S ref) := by
    change p ∈ (interfacePerturbedContactFaces U s
      (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆ interfacePerturbedContactFaces U s ref) ↔ _
    simp only [Finset.mem_symmDiff, Set.mem_symmDiff, href,
      auxiliaryContactFace_equiv_mem U s _ (auxiliaryRestrictedInterface_plaquettes_finite hS X (· ∈ K))]
  ext p
  have hchanges := auxiliarySelected_plaquetteChange_iff X hS J hJ (U.auxiliaryPlaquetteEquiv s p)
  change p ∈ interfacePerturbedContactFaces U s ρ ↔
    p ∈ (interfacePerturbedContactFaces U s ref ∆
      J.biUnion (auxiliaryIsolatedBlockChange U s X hS))
  simp only [Finset.mem_symmDiff, Finset.mem_biUnion, href, hsel, hiso]
  change U.auxiliaryPlaquetteEquiv s p ∈
    (auxiliaryInterfacePlaquettes S ρ ∆ auxiliaryInterfacePlaquettes S ref) ↔ _ at hchanges
  simp only [Set.mem_symmDiff] at hchanges ⊢
  rw [← hchanges]
  tauto

/-- The signed activity of an actual auxiliary interaction mark reads only the
reference, its contact label, and the isolated changes of its required blocks. -/
theorem auxiliaryInteractionWeight_eq_isolatedChanges (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2) (t : ℝ)
    (m : AuxiliaryInteractionMark U s X) :
    auxiliaryInteractionWeight U s X t m =
      contactActivity U.family t (some s) m.2 *
        (interfacePerturbedMobiusCoefficient
          (fun J => if ∃ p ∈ (interfacePerturbedContactFaces U s ref ∆
              J.biUnion (auxiliaryIsolatedBlockChange U s X hS)),
            p ∈ U.family.carrier (some s) m.2 then 1 else 0) m.1.val : ℝ) := by
  unfold auxiliaryInteractionWeight
  congr 2
  unfold interfacePerturbedMobiusCoefficient
  apply Finset.sum_congr rfl
  intro J hJ
  have hm := Finset.mem_powerset.mp (Finset.mem_erase.mp m.1.property).2
  rw [auxiliaryBlockContact,
    auxiliaryBlockContactFaces_eq_isolatedChanges U s X hS J ((Finset.mem_powerset.mp hJ).trans hm)]

end
end TiltedIsing.Impl.Interface
