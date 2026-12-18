-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicGasGeometry

/-! # Connected periodic summands in component form

§4.1.1 [`sec:canonical-extension`]. These are the actual summand restrictions of the
periodic coefficient, rewritten for the component decomposition.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}
local instance CanonicalPeriodicSummandsSiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance CanonicalPeriodicSummandsTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The connected-family restriction, with its nonemptiness made explicit
for the component bijection. The next theorem identifies it with the
source's existing periodic summand predicate. -/
def Summand (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) : Prop :=
  F.Nonempty ∧ (∀ D ∈ F, PeriodicSupportConnected D) ∧
    (F : Set (Finset (TransverseTorus n Θ₁ Θ₂))).Pairwise (fun D E => periodicMixedCompatible D E) ∧
    ((overlapGraph φ β hR).induce (F : Set _)).Connected ∧
    mixedFamilyPattern φ β hR F = P

/-- This component form introduces no additional summand restriction. -/
theorem summand_iff (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    Summand φ β hR P F ↔ IsPeriodicMixedSummand φ
      (historyBudget β) (historyLength β) (historyRadius β) hR P F := by
  rw [IsPeriodicMixedSummand,periodicOverlapGraph_eq]
  constructor
  · intro h
    exact ⟨h.2.1,fun _ hD _ hE hne => h.2.2.1 hD hE hne,h.2.2.2.1,h.2.2.2.2.symm⟩
  · intro h
    have hn : F.Nonempty := by
      obtain ⟨D⟩ := h.2.2.1.nonempty
      exact ⟨D.val,D.property⟩
    exact ⟨hn,h.1,fun _ hD _ hE hne => h.2.1 _ hD _ hE hne,h.2.2.1,h.2.2.2.symm⟩

/-- Every union pattern in a summand lies in the actual reference. -/
theorem mixedFamilyPattern_subset_tiling (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    (mixedFamilyPattern φ β hR F : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
  intro e he
  obtain ⟨D,hD,he⟩ := Finset.mem_biUnion.mp he
  exact periodicEnlargedFootprint_subset_tiling φ D _ _ _ hR he

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
