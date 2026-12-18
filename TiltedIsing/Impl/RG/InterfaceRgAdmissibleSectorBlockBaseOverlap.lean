-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerOverlap
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockExpandedOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOldFaceLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerCollars
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Base overlap components of copied histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion

/-- A period preserves the assigned old footprint of each base object. -/
theorem auxiliaryBaseAssignedFootprint_shift {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (l : diagonalLattice S.n S.Θ₁ S.Θ₂)
    (a : CylInterfaceBaseObject X.history.lower X.history.verticalDefects)
    (f : OrientedReferenceFace)
    (hf : f ∈ cylInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects a) :
    (interfaceTranslateBond (auxiliaryPeriodMap S l) f.1, f.2) ∈
      cylInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects a := by
  cases a with
  | inl C =>
    obtain ⟨d, hd, hdf⟩ := Set.mem_iUnion₂.mp
      (show f ∈ cylHistoryFootprint X.history.lower C from hf)
    exact Set.mem_iUnion₂.mpr ⟨d, hd,
      shift_assigned_mem X.history.lower (auxiliaryReference_periodic S) l d f hdf⟩
  | inr d => exact axisFootprint_shift_mem 2 (auxiliaryReference_periodic S) l d.val.support f hf

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The copied owner footprints induce a surjection on base components
and carry the old footprint of every source base component into that of
its image (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_baseOverlap
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let t' := A - D
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    let shift (f : OrientedReferenceFace) : OrientedReferenceFace :=
      (interfaceTranslateBond t' f.1, f.2)
    ∃ X : AuxiliaryInterfaceHistory N₀,
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      (∀ f : OrientedReferenceFace, IsWBond W f.1 →
        (f ∈ orientedReferenceFaces φ ↔ shift f ∈ orientedReferenceFaces (auxiliaryReference N₀))) ∧
      ∃ Q : AuxiliaryHistoryBaseComponent B.val → AuxiliaryHistoryBaseComponent X,
        Function.Surjective Q ∧
        (∀ C f, IsWBond W f.1 →
          f ∈ (cylInterfaceBaseFootprintComponents B.val.history.lower
            B.val.history.verticalDefects C).1 →
          shift f ∈
            (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects (Q C)).1) ∧
        (∀ C c, IsWCube W c → auxiliaryRestrictedStageChange B.val C (c - A) →
          auxiliaryRestrictedStageChange X (Q C) (c - D)) := by
  intro N₀ N' a b A D W t' T S I φ shift
  let H := B.val.history.lower
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  obtain ⟨X, hT, hS, hI, hEnergy, href, e₀, e₁, copies, lowerEdges, lowerChanges, e₂, h₂⟩ :=
    auxiliaryGas_historyBlock_copy_lowerOverlap U s h₃M t g B hB P hP root
      hM hWin N hTiles hN height
  let e := Equiv.sumCongr e₀ e₁
  let eLower : cylHistoryOverlapGraph H →g cylHistoryOverlapGraph X.history.lower :=
    ⟨e, fun {_ _} h => lowerEdges _ _ h⟩
  let F := B.val.history.verticalDefects
  let F' := X.history.verticalDefects
  let J := cylInterfaceBaseOverlapGraph H F
  let J' := cylInterfaceBaseOverlapGraph X.history.lower F'
  let E : CylInterfaceBaseObject H F → CylInterfaceBaseObject X.history.lower F' :=
    Sum.map (SimpleGraph.ConnectedComponent.map eLower) e₂
  have eLower_surj : Function.Surjective (SimpleGraph.ConnectedComponent.map eLower) := by
    intro Y
    obtain ⟨d', rfl⟩ := Y.exists_rep
    exact ⟨(cylHistoryOverlapGraph H).connectedComponentMk (e.symm d'), by
      change (cylHistoryOverlapGraph X.history.lower).connectedComponentMk (e (e.symm d')) = _
      rw [e.apply_symm_apply]
      rfl⟩
  have E_surj : Function.Surjective E := by
    intro a
    cases a with
    | inl C =>
      obtain ⟨C', hC'⟩ := eLower_surj C
      exact ⟨.inl C', congrArg Sum.inl hC'⟩
    | inr d => exact ⟨.inr (e₂.symm d), congrArg Sum.inr (e₂.apply_symm_apply d)⟩
  have base_copy (d : CylInterfaceBaseObject H F) (f : OrientedReferenceFace)
      (hfW : IsWBond W f.1) (hf : f ∈ cylInterfaceBaseAssignedFootprint H F d) :
      shift f ∈ cylInterfaceBaseAssignedFootprint X.history.lower F' (E d) := by
    cases d with
    | inl C =>
      obtain ⟨a, ha, haf⟩ := Set.mem_iUnion₂.mp (show f ∈ cylHistoryFootprint H C from hf)
      have ha' := congrArg (SimpleGraph.ConnectedComponent.map eLower)
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha)
      exact Set.mem_iUnion₂.mpr ⟨e a, ha', copies a f hfW haf⟩
    | inr d => exact (h₂ d).1 f hfW hf
  have base_support (a : CylInterfaceBaseObject H F) (f : OrientedReferenceFace)
      (hf : f ∈ cylInterfaceBaseAssignedFootprint H F a) :
      ∀ v ∈ projectedPlaquetteTriangles f.1, quotientHex Λ v ∈ P.support := by
    intro v hv
    cases a with
    | inl C =>
      obtain ⟨d, _, hdf⟩ := Set.mem_iUnion₂.mp (show f ∈ cylHistoryFootprint H C from hf)
      exact hW (auxiliaryNormalizedBlock_lowerAssignedFace_in_window U s B d f hdf
        (cylHistoryAssignedFootprint_subset H d hdf) hv)
    | inr d =>
      exact hW (auxiliaryNormalizedBlock_oldFace_in_window U s B (.inr d) f hf.1 ⟨f, hf, rfl⟩ hv)
  have base_step {a b : CylInterfaceBaseObject H F} (hab : J.Adj a b) :
      J'.Reachable (E a) (E b) := by
    by_cases he : E a = E b
    · exact he ▸ SimpleGraph.Reachable.rfl
    obtain ⟨f, ha, hb⟩ := hab.2
    obtain ⟨l, _, hlift⟩ := supportedFace_lifts (S₀).planeMatching P hP root f
      (base_support a f ha)
    exact SimpleGraph.Adj.reachable (G := J') ⟨he, _,
      base_copy a _ hlift (auxiliaryBaseAssignedFootprint_shift B.val l a f ha), base_copy b _ hlift (auxiliaryBaseAssignedFootprint_shift B.val l b f hb)⟩
  have base_path {a b : CylInterfaceBaseObject H F} (p : J.Walk a b) :
      J'.Reachable (E a) (E b) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (base_step h).trans ih
  let Q := fun (C : AuxiliaryHistoryBaseComponent B.val) =>
    C.lift (fun a => J'.connectedComponentMk (E a))
      (fun _ _ p _ => SimpleGraph.ConnectedComponent.sound (base_path p))
  have map_mk (d : CylInterfaceBaseObject H F) : Q (J.connectedComponentMk d) =
      J'.connectedComponentMk (E d) := rfl
  refine ⟨X, hT, hS, hI, hEnergy, href, Q, ?_, ?_, ?_⟩
  · intro C
    obtain ⟨a, rfl⟩ := C.exists_rep
    obtain ⟨b, hb⟩ := E_surj a
    exact ⟨J.connectedComponentMk b, (map_mk b).trans (congrArg J'.connectedComponentMk hb)⟩
  · intro C f hfW hf
    obtain ⟨a, ha, haf⟩ := Set.mem_iUnion₂.mp hf
    refine Set.mem_iUnion₂.mpr ⟨E a, ?_, base_copy a f hfW haf⟩
    exact (map_mk a).symm.trans
      (congrArg Q ((SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp ha))
  · intro C c hc hchange
    have keepLower (d : CylHistoryDefect H) (hd : auxiliaryOwnerBaseComponent B.val (.inl d) = C) :
        auxiliaryOwnerBaseComponent X (.inl (e d)) = Q C := by
      exact (congrArg Q hd : Q (auxiliaryOwnerBaseComponent B.val (.inl d)) = Q C)
    have keepVertical (d : ↥F) (hd : auxiliaryOwnerBaseComponent B.val (.inr d) = C) :
        auxiliaryOwnerBaseComponent X (.inr (e₂ d)) = Q C := by
      exact (congrArg Q hd : Q (auxiliaryOwnerBaseComponent B.val (.inr d)) = Q C)
    apply (auxiliaryRestrictedStageChanges_iff_owner X h₃N (Q C) (c - D)).mpr
    rcases (auxiliaryRestrictedStageChanges_iff_owner B.val h₃M C (c - A)).mp hchange with
      ⟨d, hd, hdc⟩ | ⟨d, hd, hdc⟩ | ⟨d, hd, hdc⟩
    · exact Or.inl ⟨e₀ d, keepLower (.inl d) hd, lowerChanges (.inl d) c hc hdc⟩
    · exact Or.inr (Or.inl ⟨e₁ d, keepLower (.inr d) hd, lowerChanges (.inr d) c hc hdc⟩)
    · exact Or.inr (Or.inr ⟨e₂ d, keepVertical d hd, (h₂ d).2 c hc hdc⟩)

end TiltedIsing.Impl.RG
