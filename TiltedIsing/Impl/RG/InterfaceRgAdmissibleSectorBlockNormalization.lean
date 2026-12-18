-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockExpandedOverlap
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerOverlap
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOldFaceLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBinaryBlocks
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryDefectRebase
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryQuotientSupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Normalization of the copied history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion

open TiltedIsing.Impl.Sos.EnlargedGas

private theorem exists_shift_eq_of_cylOrientedFace_eq {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (f g : OrientedReferenceFace) (h : cylOrientedFace G f = cylOrientedFace G g) :
    ∃ l : L, (interfaceTranslateBond (G l) g.1, g.2) = f := by
  have hc : (QuotientAddGroup.mk f.1.1 : Cube ⧸ G.range) = QuotientAddGroup.mk g.1.1 :=
    congrArg (fun q : CylOrientedFace G => q.1.1) h
  obtain ⟨l, hl⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hn : f.1.2 = g.1.2 := congrArg (fun q : CylOrientedFace G => q.1.2) h
  have hs : f.2 = g.2 := congrArg (fun q : CylOrientedFace G => q.2) h
  refine ⟨l, Prod.ext (Prod.ext ?_ hn.symm) hs.symm⟩
  change g.1.1 + G l = f.1.1
  rw [hl]
  abel

private theorem expandedFootprint_shift {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (C : AuxiliaryHistoryBaseComponent X)
    (l : diagonalLattice S.n S.Θ₁ S.Θ₂) (f : OrientedReferenceFace)
    (hf : f ∈ cylInterfaceExpandedFootprint X.history C) :
    (interfaceTranslateBond (auxiliaryPeriodMap S l) f.1, f.2) ∈
      cylInterfaceExpandedFootprint X.history C := by
  let G := auxiliaryPeriodMap S
  let fshift (q : OrientedReferenceFace) : OrientedReferenceFace :=
    (interfaceTranslateBond (G l) q.1, q.2)
  let vshift := translateHex (diagProj (G l))
  have tri (q : OrientedReferenceFace) {v : HexVertex}
      (hv : v ∈ projectedPlaquetteTriangles q.1) :
      vshift v ∈ projectedPlaquetteTriangles (fshift q).1 := by
    change vshift v ∈ (projectedPlaquetteTriangles (interfaceTranslateBond (G l) q.1) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond]
    exact ⟨v, hv, rfl⟩
  rw [auxiliaryExpandedFootprint_eq] at hf ⊢
  obtain ⟨hφ, v, hv, hregion⟩ := hf
  refine ⟨orientedFace_shift_mem (auxiliaryReference_periodic S) l f hφ, vshift v, tri f hv, ?_⟩
  rcases hregion with hold | ⟨c, hc, hvc⟩
  · obtain ⟨q, hq, hvq⟩ := hold
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    refine Or.inl ⟨fshift q, Set.mem_iUnion₂.mpr
      ⟨d, hd, auxiliaryBaseAssignedFootprint_shift X l d q hqd⟩, ?_⟩
    exact (mem_projectedPlaquetteTriangles_iff _ _).mp
      (tri q ((mem_projectedPlaquetteTriangles_iff _ _).mpr hvq))
  · refine Or.inr ⟨c + G l, ?_, ?_⟩
    · let keep := fun D => D = C
      have hp := auxiliaryRestrictedLower_periodic X keep
      let H := X.history.lower
      let F := X.history.verticalDefects
      let y := c + G l
      change (cylInterfaceRestrictedIntermediate H F keep y ≠ auxiliaryReference S y ∨
        cylInterfaceRestrictedOutput H F keep y ≠ auxiliaryReference S y ∨
        cylInterfaceRestrictedInterface X.history keep y ≠ auxiliaryReference S y)
      dsimp only [y, G]
      rw [hp.1, hp.2, auxiliaryRestrictedInterface_periodic X keep, auxiliaryReference_periodic S]
      exact hc
    · obtain ⟨k, hk⟩ := cubeProjection_mem_hexTri hvc
      rw [hk]
      change translateHex (diagProj (G l)) (hexTri c k) ∈ cubeProjectionTriangles (c + G l)
      rw [← hexTri_translate]
      exact hexTri_mem_projection _ k

private theorem expandedComponents_eq_singleton
    {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D] (F : V → Finset D)
    (h : (overlapGraph F).Connected) :
    mixedComponents F Finset.univ = {Finset.univ} := by
  symm
  apply TiltedIsing.Impl.Sos.EnlargedGas.overlapPartition_unique
  refine ⟨by simp, ?_, ?_⟩
  · intro B hB
    obtain rfl := Finset.mem_singleton.mp hB
    have : Nonempty V := h.nonempty
    exact ⟨Finset.univ_nonempty, (overlapGraphUnivIso F).connected_iff.mpr h⟩
  · intro B hB B' hB' hne
    exact (hne ((Finset.mem_singleton.mp hB).trans (Finset.mem_singleton.mp hB').symm)).elim

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The history copied from an actual normalized gas block is itself a
normalized block. Every source expanded overlap is preserved by the base
component map, allowing two source components with the same image to
coalesce (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_normalized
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
    ∃ B' : AuxiliaryNormalizedBlock N₀,
      (∀ c, MeetsW W c →
        B'.val.history.lower.intermediate (c - D) = T (c - A) ∧
        B'.val.history.lower.finalSurface (c - D) = S (c - A) ∧
        B'.val.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T B'.val.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S B'.val.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I B'.val.history.interface ∧
      B'.val.history.excess = B.val.history.excess ∧
      ∃ Q : AuxiliaryHistoryBaseComponent B.val → AuxiliaryHistoryBaseComponent B'.val,
        Function.Surjective Q ∧ ∀ C f, IsWBond W f.1 →
          f ∈ cylInterfaceExpandedFootprint B.val.history C →
          shift f ∈ cylInterfaceExpandedFootprint B'.val.history (Q C) := by
  intro N₀ N' a b A D W t' T S I φ shift
  classical
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  obtain ⟨X, hT, hS, hI, hEnergy, Q, hQ, hcopy⟩ :=
    auxiliaryGas_historyBlock_copy_expandedFootprints U s h₃M t g B hB P hP root
      hM hWin N hTiles hN height
  let E := auxiliaryHistoryExpandedFootprint B.val
  let E' := auxiliaryHistoryExpandedFootprint X
  let G := overlapGraph E
  let G' := overlapGraph E'
  have sourceConnected : G.Connected := by
    have h := (auxiliaryHistoryExpandedComponents_isOverlapPartition B.val).2.1 Finset.univ
      (B.property.symm ▸ Finset.mem_singleton_self Finset.univ)
    exact (overlapGraphUnivIso E).connected_iff.mp h.2
  have copyEdge {C D : AuxiliaryHistoryBaseComponent B.val} (hCD : G.Adj C D) :
      G'.Reachable (Q C) (Q D) := by
    by_cases same : Q C = Q D
    · exact same ▸ SimpleGraph.Reachable.rfl
    obtain ⟨q, hqC, hqD⟩ := Finset.not_disjoint_iff.mp hCD.2
    have rep (C : AuxiliaryHistoryBaseComponent B.val) (hq : q ∈ E C) :
        q ∈ cylOrientedFace (auxiliaryPeriodMap S₀) '' cylInterfaceExpandedFootprint B.val.history C := by
      have hh : q ∈ (E C : Set _) := hq
      unfold E auxiliaryHistoryExpandedFootprint at hh
      rwa [Set.Finite.coe_toFinset] at hh
    obtain ⟨f, hf, hqf⟩ := rep C hqC
    obtain ⟨g, hg, hqg⟩ := rep D hqD
    obtain ⟨l, hl⟩ := exists_shift_eq_of_cylOrientedFace_eq (auxiliaryPeriodMap S₀) f g
      (hqf.trans hqg.symm)
    have hfD : f ∈ cylInterfaceExpandedFootprint B.val.history D :=
      hl ▸ expandedFootprint_shift B.val D l g hg
    obtain ⟨k, _, hw⟩ := supportedFace_lifts (S₀).planeMatching P hP root f
      (fun v hv => hW (auxiliaryNormalizedBlock_expandedFace_in_window U s B C f hf hv))
    let w : OrientedReferenceFace :=
      (interfaceTranslateBond (auxiliaryPeriodMap S₀ k) f.1, f.2)
    let z := cylOrientedFace (auxiliaryPeriodMap N₀) (shift w)
    have contains (C : AuxiliaryHistoryBaseComponent B.val)
        (hf : f ∈ cylInterfaceExpandedFootprint B.val.history C) : z ∈ E' (Q C) := by
      change z ∈ (auxiliaryHistoryExpandedFootprint X (Q C) : Set _)
      rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
      exact ⟨shift w, hcopy C w hw (expandedFootprint_shift B.val C k f hf), rfl⟩
    exact SimpleGraph.Adj.reachable (G := G') ⟨same,
      Finset.not_disjoint_iff.mpr ⟨z, contains C hf, contains D hfD⟩⟩
  have copyWalk {C D : AuxiliaryHistoryBaseComponent B.val} (p : G.Walk C D) :
      G'.Reachable (Q C) (Q D) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (copyEdge h).trans ih
  have targetConnected : G'.Connected := by
    have : Nonempty (AuxiliaryHistoryBaseComponent X) := sourceConnected.nonempty.map Q
    constructor
    intro C' D'
    obtain ⟨C, rfl⟩ := hQ C'
    obtain ⟨D, rfl⟩ := hQ D'
    obtain ⟨p⟩ := sourceConnected C D
    exact copyWalk p
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃M g B hB N hTiles
  obtain ⟨Y, hY, hYT, hYS, hYI⟩ :=
    auxiliaryNormalizedBlock_historyCopy U s B P hP root hM hW N hN h₃M h₃N height
  have eT := auxiliaryStageCopy_eq_of_support N' W A D φ T _ _ hYT hT
  have eS := auxiliaryStageCopy_eq_of_support N' W A D φ S _ _ hYS hS
  have eI := auxiliaryStageCopy_eq_of_support N' W A D φ I _ _ hYI hI
  have hspins (c : Cube) (hc : MeetsW W c) :
      X.history.lower.intermediate (c - D) = T (c - A) ∧
      X.history.lower.finalSurface (c - D) = S (c - A) ∧
      X.history.interface (c - D) = I (c - A) := by
    rw [← eT, ← eS, ← eI]
    exact hY c hc
  refine ⟨⟨X, ?_⟩, hspins, hT, hS, hI, hEnergy, Q, hQ, hcopy⟩
  unfold auxiliaryHistoryExpandedComponents
  exact expandedComponents_eq_singleton _ targetConnected

end TiltedIsing.Impl.RG
