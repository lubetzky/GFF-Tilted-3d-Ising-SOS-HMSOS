-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryNormalizedMarks
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryEnergy

/-! # Energy of normalized auxiliary block collections -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
/-- Inserting a finite compatible collection realizes the sum of the isolated
blocks' excesses on the actual matching cylinder. -/
theorem auxiliaryNormalizedBlocks_exists_excess
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (F : AuxiliaryCompatibleBlocks S₀) :
    ∃ X : AuxiliaryInterfaceHistory S₀, auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X = F.val ∧
      X.history.excess = F.val.sum (fun B : AuxiliaryNormalizedBlock S₀ => B.val.history.excess) := by
  obtain ⟨F, hp⟩ := F
  change ∃ X : AuxiliaryInterfaceHistory S₀, auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X = F ∧
    X.history.excess = F.sum (fun B : AuxiliaryNormalizedBlock S₀ => B.val.history.excess)
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨auxiliaryEmptyHistory S₀ hS, auxiliaryNormalizedBlocks_empty hS,
      (auxiliaryEmptyHistory_excess S₀ hS).trans Finset.sum_empty.symm⟩
  | @insert B F hB ih =>
    have hf : (↑F : Set (AuxiliaryNormalizedBlock S₀)).Pairwise
        (fun A D => Disjoint (auxiliaryHistoryExpandedFaces A.val) (auxiliaryHistoryExpandedFaces D.val)) :=
      hp.mono (fun _ ha => Finset.mem_insert_of_mem ha)
    obtain ⟨Y, hY, hEnergy⟩ := ih hf
    have hd : Disjoint (auxiliaryHistoryExpandedFaces B.val) (auxiliaryHistoryExpandedFaces Y) := by
      rw [← auxiliaryNormalizedBlocks_window hS Y, hY]
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨D, hDF, hD⟩ := Finset.mem_biUnion.mp hq'
      exact Finset.disjoint_left.mp (hp (Finset.mem_insert_self B F)
        (Finset.mem_insert_of_mem hDF) (fun he => hB (he.symm ▸ hDF))) hq hD
    refine ⟨auxiliaryUnionHistory B.val Y hd hS, ?_, ?_⟩
    · calc
        auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS (auxiliaryUnionHistory B.val Y hd hS) =
            auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS B.val ∪
              auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS Y :=
          auxiliaryNormalizedBlocks_union (S := U.sectorEquiv s) hS B.val Y hd
        _ = insert B F := by
          rw [auxiliaryNormalizedBlocks_singleton (S := U.sectorEquiv s) hS B, hY, Finset.singleton_union]
    · rw [auxiliaryUnionHistory_excess_add U s B.val Y hd hS, hEnergy, Finset.sum_insert hB]

/-- Normalization preserves total energy, evaluated as the sum of the independent
normalized block activities' energy parameters. -/
theorem auxiliaryNormalizedBlocks_excess
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (X : AuxiliaryInterfaceHistory S₀) :
    X.history.excess = (auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X).sum (fun B : AuxiliaryNormalizedBlock S₀ => B.val.history.excess) := by
  obtain ⟨Y, hY, he⟩ := auxiliaryNormalizedBlocks_exists_excess U s hS
    ⟨auxiliaryNormalizedBlocks hS X, auxiliaryNormalizedBlocks_pairwise hS X⟩
  have hEq : Y = X := auxiliaryNormalizedBlocks_injective hS hY
  rw [hEq] at he
  exact he

end
end TiltedIsing.Impl.Interface
