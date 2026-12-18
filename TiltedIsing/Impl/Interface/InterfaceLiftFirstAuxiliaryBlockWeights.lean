-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalizedGas
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryBinaryWeights
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Contact traces and excess of compatible block subfamilies

See the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §3.3.8 [`sec:interface-perturbed-absolute-history`]. Every compatible subfamily has its own
actual reconstructed history on the common auxiliary cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
open scoped Classical symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "R" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

/-- A disjoint normalized collection realizes the exact additive excess
and the union of the individual contact changes. -/
theorem auxiliaryLiftFirstNormalizedBlocks_exists_weightData
    (hS : AuxiliarySectorVerticalActive S₀) (F : AuxiliaryLiftFirstCompatibleBlocks S₀) :
    ∃ X : AuxiliaryInterfaceHistory S₀, auxiliaryLiftFirstNormalizedBlocks hS X = F.val ∧
      X.history.excess = F.val.sum (fun B : AuxiliaryLiftFirstNormalizedBlock S₀ => B.val.history.excess) ∧
      interfacePerturbedContactFaces U s X.history.interface ∆ R =
        F.val.biUnion (auxiliaryLiftFirstNormalizedBlockChange U s) := by
  obtain ⟨F, hF⟩ := F
  change ∃ X : AuxiliaryInterfaceHistory S₀, auxiliaryLiftFirstNormalizedBlocks hS X = F ∧
    X.history.excess = F.sum (fun B : AuxiliaryLiftFirstNormalizedBlock S₀ => B.val.history.excess) ∧ interfacePerturbedContactFaces U s X.history.interface ∆ R =
      F.biUnion (auxiliaryLiftFirstNormalizedBlockChange U s)
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨auxiliaryEmptyHistory S₀ hS, auxiliaryLiftFirstNormalizedBlocks_empty hS,
      (auxiliaryEmptyHistory_excess S₀ hS).trans Finset.sum_empty.symm, ?_⟩
    change R ∆ R = _
    simp
  | @insert B F hB ih =>
    have hf : (↑F : Set (AuxiliaryLiftFirstNormalizedBlock S₀)).Pairwise
        (fun A D => Disjoint (auxiliaryLiftFirstExpandedFaces A.val) (auxiliaryLiftFirstExpandedFaces D.val)) :=
      hF.mono (fun _ ha => Finset.mem_insert_of_mem ha)
    obtain ⟨Y, hY, he, hc⟩ := ih hf
    have hd : Disjoint (auxiliaryLiftFirstExpandedFaces B.val) (auxiliaryLiftFirstExpandedFaces Y) := by
      rw [← auxiliaryLiftFirstNormalizedBlocks_window hS Y, hY]
      apply Finset.disjoint_left.mpr
      intro q hq hq'
      obtain ⟨D, hDF, hD⟩ := Finset.mem_biUnion.mp hq'
      exact Finset.disjoint_left.mp (hF (Finset.mem_insert_self B F)
        (Finset.mem_insert_of_mem hDF) (fun h => hB (h.symm ▸ hDF))) hq hD
    refine ⟨auxiliaryLiftFirstUnionHistory B.val Y hd hS, ?_, ?_, ?_⟩
    · rw [auxiliaryLiftFirstNormalizedBlocks_union, auxiliaryLiftFirstNormalizedBlocks_singleton,
        hY, Finset.singleton_union]
    · rw [auxiliaryLiftFirstUnionHistory_excess_add U s B.val Y hd hS, he, Finset.sum_insert hB]
    · ext p
      rw [(auxiliaryLiftFirstUnion_contactChange U s B.val Y hd hS p).1, hc]
      simp only [Finset.biUnion_insert, Finset.mem_union, auxiliaryLiftFirstNormalizedBlockChange]

/-- The actual normalized collection of a history retains its total excess
and reconstructs every contact face by toggling the isolated changes. -/
theorem auxiliaryLiftFirstNormalizedBlocks_weightData
    (hS : AuxiliarySectorVerticalActive S₀) (X : AuxiliaryInterfaceHistory S₀) :
    X.history.excess = (auxiliaryLiftFirstNormalizedBlocks hS X).sum (fun B : AuxiliaryLiftFirstNormalizedBlock S₀ => B.val.history.excess) ∧
      interfacePerturbedContactFaces U s X.history.interface =
        R ∆ (auxiliaryLiftFirstNormalizedBlocks hS X).biUnion (auxiliaryLiftFirstNormalizedBlockChange U s) := by
  obtain ⟨Y, hY, he, hc⟩ := auxiliaryLiftFirstNormalizedBlocks_exists_weightData U s hS
    ⟨auxiliaryLiftFirstNormalizedBlocks hS X, auxiliaryLiftFirstNormalizedBlocks_pairwise hS X⟩
  have hEq : Y = X := auxiliaryLiftFirstNormalizedBlocks_injective hS hY
  rw [hEq] at he hc
  refine ⟨he, ?_⟩
  rw [← hc, symmDiff_comm R _, symmDiff_assoc, symmDiff_self, symmDiff_bot]

/-- The contact predicate assigned to a compatible subfamily agrees with
the predicate on its actual reconstructed auxiliary history. -/
theorem auxiliaryLiftFirstNormalizedContact_eq_reconstructed
    (hS : AuxiliarySectorVerticalActive S₀) (F : AuxiliaryLiftFirstCompatibleBlocks S₀)
    (x : U.family.Label (some s)) :
    let X := (auxiliaryLiftFirstNormalizedBlocksEquiv hS).symm F
    auxiliaryLiftFirstNormalizedContact U s x F.val =
      if ∃ p ∈ interfacePerturbedContactFaces U s X.history.interface,
        p ∈ U.family.carrier (some s) x then 1 else 0 := by
  intro X
  have hF : auxiliaryLiftFirstNormalizedBlocks hS X = F.val :=
    congrArg Subtype.val ((auxiliaryLiftFirstNormalizedBlocksEquiv hS).apply_symm_apply F)
  have hc := (auxiliaryLiftFirstNormalizedBlocks_weightData U s hS X).2
  rw [hF] at hc
  unfold auxiliaryLiftFirstNormalizedContact
  rw [← hc]

end
end TiltedIsing.Impl.Interface
