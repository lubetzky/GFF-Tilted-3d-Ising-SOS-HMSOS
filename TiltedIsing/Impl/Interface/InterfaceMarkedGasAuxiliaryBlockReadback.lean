-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySelectedHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySpinUnion
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteSupport
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Recovering selected auxiliary blocks from the restricted output -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "ref" => auxiliaryReference S
local notation "Bₓ" => AuxiliaryHistoryBaseComponent X
local notation "Blocks" => auxiliaryHistoryExpandedComponents X

include hS in
/-- A retained base component forces a spin change in the restricted interface.
Otherwise all three restricted sorting stages are the unchanged reference and all
their defect families are empty. -/
theorem auxiliaryRestrictedInterface_changed_some
    (keep : Bₓ → Prop) (B : Bₓ) (hB : keep B) :
    ∃ c, cylInterfaceRestrictedInterface X.history keep c ≠ ref c := by
  by_contra! h
  let Y := auxiliaryRestrictedHistory X keep hS
  have hI : Y.history.interface = ref := funext h
  have hR : Y.history.lower.finalSurface = ref := by
    rw [← Y.history.verticalTetris, hI, auxiliaryReference_tetris_self S 2 hS.ne']
  have hT : Y.history.lower.intermediate = ref := by
    by_cases hn : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0
    · rw [← (Y.innerStep.2 hn).1, hR, auxiliaryReference_tetris_self S 1 hn]
    · rw [← Y.innerStep.1 (not_ne_iff.mp hn), hR]
  have h0 := cylDefectFamily_empty_of_patch_eq _ Y.history.lower.outerSeparated
    Y.history.lower.outerSupportsNonempty (Y.history.lower.intermediateIsPatch.symm.trans hT)
  have h1 := cylDefectFamily_empty_of_patch_eq _ Y.history.lower.innerSeparated
    Y.history.lower.innerSupportsNonempty (Y.history.lower.finalIsPatch.symm.trans (hR.trans hT.symm))
  have h2 := cylDefectFamily_empty_of_patch_eq _ Y.history.verticalSeparated
    Y.history.verticalNonempty (Y.history.interfaceIsPatch.symm.trans (hI.trans hR.symm))
  obtain ⟨o, ho⟩ := B.nonempty_supp
  have hoB := (SimpleGraph.ConnectedComponent.mem_supp_iff B o).mp ho
  rcases o with l | d
  · obtain ⟨a, ha⟩ := l.nonempty_supp
    have haL := (SimpleGraph.ConnectedComponent.mem_supp_iff l a).mp ha
    rcases a with d | d
    · have hd : d.val ∈ cylInterfaceRetainedOuterDefects X.history.lower X.history.verticalDefects keep :=
        Finset.mem_filter.mpr ⟨d.2, d.2, by
          simpa only [cylInterfaceLowerBaseObject, haL, hoB] using hB⟩
      change d.val ∈ Y.history.lower.outerDefects at hd
      simp [h0] at hd
    · have hd : d.val ∈ cylInterfaceRetainedInnerDefects X.history.lower X.history.verticalDefects keep :=
        Finset.mem_filter.mpr ⟨d.2, d.2, by
          simpa only [cylInterfaceLowerBaseObject, haL, hoB] using hB⟩
      have hn : lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0 := fun hz => by
        have he := (auxiliaryHistory_inactiveDefects X).2 hz
        have hmem := d.2
        simp [he] at hmem
      let f := auxiliaryRestrictedInnerDefect X keep hS hn
      have hmem : f ⟨d.val, hd⟩ ∈ auxiliaryRestrictedInnerFamily X keep hS := by
        rw [auxiliaryRestrictedInnerFamily, dite_eq_left hn]
        exact (cylRebasedFamily_mem_iff f _).mpr ⟨_, rfl⟩
      change f ⟨d.val, hd⟩ ∈ Y.history.lower.innerDefects at hmem
      rw [h1] at hmem
      exact Finset.notMem_empty _ hmem
  · have hd : d.val ∈ cylInterfaceRetainedVerticalDefects X.history keep :=
      Finset.mem_filter.mpr ⟨d.2, d.2, by simpa only [hoB] using hB⟩
    let f := auxiliaryRestrictedVerticalDefect X keep hS
    have hmem : f ⟨d.val, hd⟩ ∈ Y.history.verticalDefects :=
      (cylRebasedFamily_mem_iff f _).mpr ⟨_, rfl⟩
    rw [h2] at hmem
    exact Finset.notMem_empty _ hmem

private theorem auxiliaryBlocks_disjoint_changedCubes
    {K L : Finset Bₓ} (hK : K ∈ Blocks) (hL : L ∈ Blocks) (hne : K ≠ L) (c : Cube)
    (hc : cylInterfaceRestrictedInterface X.history (· ∈ K) c ≠ ref c)
    (hd : cylInterfaceRestrictedInterface X.history (· ∈ L) c ≠ ref c) : False := by
  let b : Bond := (c, 0)
  let v := (plaquetteEdge b.1 b.2).1
  have hv : v ∈ cubeProjectionTriangles c := (plaquette_firstTriangle_mem_both_endpoints b).1
  obtain ⟨q, hq, hvq⟩ := auxiliaryReference_covers_triangle S v
  obtain ⟨B, hb, hQ⟩ := auxiliaryRestrictedInterface_changedCube_mem_footprint X _ c hc hq hvq hv
  obtain ⟨D, hd, hQ'⟩ := auxiliaryRestrictedInterface_changedCube_mem_footprint X _ c hd hq hvq hv
  have hdis := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.2
    hK hL hne B hb D hd).2
  exact Finset.disjoint_left.mp hdis hQ hQ'

include hS in
/-- Distinct selections of actual expanded blocks yield distinct restricted interfaces. -/
theorem auxiliarySelectedInterface_injective :
    Function.Injective (fun J : {J : Finset (Finset Bₓ) // J ⊆ Blocks} =>
      cylInterfaceRestrictedInterface X.history (fun B => ∃ K ∈ J.val, B ∈ K)) := by
  intro J L he
  apply Subtype.ext
  have hsub (A D : {J : Finset (Finset Bₓ) // J ⊆ Blocks})
      (hEq : cylInterfaceRestrictedInterface X.history (fun B => ∃ K ∈ A.val, B ∈ K) =
        cylInterfaceRestrictedInterface X.history (fun B => ∃ K ∈ D.val, B ∈ K)) :
      A.val ⊆ D.val := by
    intro K hKA
    obtain ⟨B, hBK⟩ := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1 K
      (A.2 hKA)).1
    obtain ⟨c, hc⟩ := auxiliaryRestrictedInterface_changed_some X hS (· ∈ K) B hBK
    have hCA := (auxiliaryRestrictedInterface_changed_iff X hS (· ∈ K) c).mp hc
    obtain ⟨B', hB', hsingle⟩ := hCA
    have hcd := (auxiliaryRestrictedInterface_changed_iff X hS (fun B => ∃ K ∈ A.val, B ∈ K) c).mpr
      ⟨B', ⟨K, hKA, hB'⟩, hsingle⟩
    rw [hEq] at hcd
    obtain ⟨E, ⟨K', hK'D, hEK'⟩, hE⟩ := (auxiliaryRestrictedInterface_changed_iff X hS _ c).mp hcd
    have hck := (auxiliaryRestrictedInterface_changed_iff X hS (· ∈ K') c).mpr ⟨E, hEK', hE⟩
    by_cases hh : K = K'
    · exact hh ▸ hK'D
    · exact (auxiliaryBlocks_disjoint_changedCubes X (A.2 hKA) (D.2 hK'D) hh c hc hck).elim
  exact Finset.Subset.antisymm (hsub J L he) (hsub L J he.symm)

end
end TiltedIsing.Impl.Interface
