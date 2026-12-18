-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerFootprints
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOldFaceLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerCollars
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Carried lower overlaps of copied normalized blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion

private theorem shift_negative_face_mem {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {ρ : Cube → Bool} (hp : CylPeriodic G ρ) (l : L) (f : OrientedReferenceFace)
    (hf : f ∉ orientedReferenceFaces ρ) :
    (interfaceTranslateBond (G l) f.1, f.2) ∉ orientedReferenceFaces ρ := by
  intro hh
  apply hf
  rcases f with ⟨⟨c, j⟩, tag⟩
  simpa [interfaceTranslateBond, add_assoc] using orientedFace_shift_mem hp (-l) _ hh

/-- A physical period preserves membership in the carried lower footprint. -/
theorem shift_assigned_mem {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {φ : Cube → Bool} {hφ : IsMonotoneSurface φ} (H : CylTwoStepHistory G φ hφ)
    (hp : CylPeriodic G φ) (l : L) (d : CylHistoryDefect H)
    (f : OrientedReferenceFace) (hf : f ∈ cylHistoryAssignedFootprint H d) :
    (interfaceTranslateBond (G l) f.1, f.2) ∈ cylHistoryAssignedFootprint H d := by
  let shift (q : OrientedReferenceFace) : OrientedReferenceFace :=
    (interfaceTranslateBond (G l) q.1, q.2)
  rcases d with a | a
  · exact axisFootprint_shift_mem 0 hp l a.val.support f hf
  · obtain ⟨q, hq, hfq⟩ := Set.mem_iUnion₂.mp (show f ∈ cylHistoryCarriedFootprint H a from hf)
    have hq' := axisFootprint_shift_mem 1 H.intermediatePeriodic.1 l a.val.support q hq
    show shift f ∈ cylHistoryCarriedFootprint H a
    refine Set.mem_iUnion₂.mpr ⟨shift q, hq', ?_⟩
    rcases hfq with hcommon | ⟨b, hb, hf⟩
    · exact Or.inl ⟨congrArg shift hcommon.1,
        orientedFace_shift_mem H.intermediatePeriodic.1 l q hcommon.2.1,
        orientedFace_shift_mem hp l q hcommon.2.2⟩
    · exact Or.inr ⟨b,
        ⟨orientedFace_shift_mem b.val.periodicBubbleFree.1 l q hb.1,
          shift_negative_face_mem hp l q hb.2⟩,
        axisFootprint_shift_mem 0 hp l b.val.support f hf⟩

/-- A lower defect changes a cube when its spin differs from the graph
of the inverse step at which it is applied. -/
def auxiliaryLowerOwnerChanges {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : CylHistoryDefect X.history.lower) (c : Cube) : Prop :=
  d.elim (fun a => a.val.configuration c ≠ auxiliaryReference S c)
    (fun a => a.val.configuration c ≠ X.history.lower.intermediate c)

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

private theorem lowerAssignedFootprint_forward
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {S' : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S') (t : Cube)
    (e₀ : CylHistoryOuterDefect B.val.history.lower ≃ CylHistoryOuterDefect X.history.lower)
    (e₁ : CylHistoryInnerDefect B.val.history.lower ≃ CylHistoryInnerDefect X.history.lower)
    (href : ∀ f : OrientedReferenceFace, IsWBond (P.liftComponent root) f.1 →
      f ∈ orientedReferenceFaces (auxiliaryReference S₀) →
      (interfaceTranslateBond t f.1, f.2) ∈ orientedReferenceFaces (auxiliaryReference S'))
    (hOuter : ∀ d f, IsWBond (P.liftComponent root) f.1 →
      f ∈ cylHistoryOuterFootprint B.val.history.lower d →
      (interfaceTranslateBond t f.1, f.2) ∈ cylHistoryOuterFootprint X.history.lower (e₀ d))
    (hAdded : ∀ (d : CylHistoryOuterDefect B.val.history.lower) f, IsWBond (P.liftComponent root) f.1 →
      f ∈ cylAxisDefectAddedFaces d.val →
      (interfaceTranslateBond t f.1, f.2) ∈ cylAxisDefectAddedFaces (e₀ d).val)
    (hInner : ∀ d f, IsWBond (P.liftComponent root) f.1 →
      f ∈ cylHistoryInnerFootprint B.val.history.lower d →
      (interfaceTranslateBond t f.1, f.2) ∈ cylHistoryInnerFootprint X.history.lower (e₁ d))
    (d : CylHistoryDefect B.val.history.lower) (f : OrientedReferenceFace)
    (hfW : IsWBond (P.liftComponent root) f.1)
    (hf : f ∈ cylHistoryAssignedFootprint B.val.history.lower d) :
    (interfaceTranslateBond t f.1, f.2) ∈
      cylHistoryAssignedFootprint X.history.lower (Equiv.sumCongr e₀ e₁ d) := by
  let H := B.val.history.lower
  let G := auxiliaryPeriodMap S₀
  let shift (f : OrientedReferenceFace) : OrientedReferenceFace :=
    (interfaceTranslateBond t f.1, f.2)
  rcases d with a | a
  · exact hOuter a f hfW hf
  · obtain ⟨q, hq, hc⟩ := Set.mem_iUnion₂.mp (show f ∈ cylHistoryCarriedFootprint H a from hf)
    show shift f ∈ cylHistoryCarriedFootprint X.history.lower (e₁ a)
    rcases hc with hc | ⟨b, hb, hr⟩
    · obtain rfl := hc.1
      exact Set.mem_iUnion₂.mpr ⟨shift f, hInner a f hfW hq,
        Or.inl ⟨rfl, (hInner a f hfW hq).1, href f hfW hc.2.2⟩⟩
    · obtain ⟨l, _, hlift⟩ := supportedFace_lifts (S₀).planeMatching P hP root q
        (fun v hv => hW (auxiliaryNormalizedBlock_innerOwnerFace_in_window U s B a q hq hv))
      let q' : OrientedReferenceFace := (interfaceTranslateBond (G l) q.1, q.2)
      have hq' : q' ∈ cylHistoryInnerFootprint H a :=
        axisFootprint_shift_mem 1 H.intermediatePeriodic.1 l a.val.support q hq
      have hb' : q' ∈ cylAxisDefectAddedFaces b.val :=
        ⟨orientedFace_shift_mem b.val.periodicBubbleFree.1 l q hb.1,
          shift_negative_face_mem (auxiliaryReference_periodic S₀) l q hb.2⟩
      exact Set.mem_iUnion₂.mpr ⟨shift q', hInner a q' hlift hq',
        Or.inr ⟨e₀ b, hAdded b q' hlift hb', hOuter b f hfW hr⟩⟩

/-- The actual owner bijections preserve the lower carried-overlap graph
in the forward direction. Each source edge has a single common-lift
representative of its shared face; the new faces witnessing its carriers
can be lifted separately (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_lowerOverlap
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
      ∃ (e₀ : CylHistoryOuterDefect B.val.history.lower ≃ CylHistoryOuterDefect X.history.lower)
        (e₁ : CylHistoryInnerDefect B.val.history.lower ≃ CylHistoryInnerDefect X.history.lower),
        let e := Equiv.sumCongr e₀ e₁
        (∀ d f, IsWBond W f.1 → f ∈ cylHistoryAssignedFootprint B.val.history.lower d →
          (interfaceTranslateBond t' f.1, f.2) ∈ cylHistoryAssignedFootprint X.history.lower (e d)) ∧
        (∀ d d', (cylHistoryOverlapGraph B.val.history.lower).Adj d d' →
          (cylHistoryOverlapGraph X.history.lower).Adj (e d) (e d')) ∧
        (∀ d c, IsWCube W c → auxiliaryLowerOwnerChanges B.val d (c - A) →
          auxiliaryLowerOwnerChanges X (e d) (c - D)) ∧
        ∃ e₂ : ↥B.val.history.verticalDefects ≃ ↥X.history.verticalDefects,
          ∀ d, (∀ f, IsWBond W f.1 →
            f ∈ cylInterfaceBaseAssignedFootprint B.val.history.lower B.val.history.verticalDefects (.inr d) →
            (interfaceTranslateBond t' f.1, f.2) ∈
              cylInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects (.inr (e₂ d))) ∧
            (∀ c, IsWCube W c → d.val.configuration (c - A) ≠ S (c - A) →
              (e₂ d).val.configuration (c - D) ≠ X.history.lower.finalSurface (c - D)) := by
  intro N₀ N' a b A D W t' T S I φ shift
  let H := B.val.history.lower
  let G := auxiliaryPeriodMap S₀
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  obtain ⟨X, hT, hS, hI, hEnergy, href, ⟨e₀, h₀⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩⟩ :=
    auxiliaryGas_historyBlock_copy_ownerFootprints U s h₃M t g B hB P hP root
      hM hWin N hTiles hN height
  let e := Equiv.sumCongr e₀ e₁
  have copies := lowerAssignedFootprint_forward U s B P hP root hW X t' e₀ e₁
    (fun f hf => (href f hf).mp) (fun d => (h₀ d).1.1) (fun d => (h₀ d).2.1) (fun d => (h₁ d).1.1)
  refine ⟨X, hT, hS, hI, hEnergy, href, e₀, e₁, copies, ?_, ?_, e₂, fun d => ⟨(h₂ d).1.1, (h₂ d).2⟩⟩
  · intro d d' hadj
    obtain ⟨q, hqd, hqd'⟩ := hadj.2
    obtain ⟨l, _, hlift⟩ := supportedFace_lifts (S₀).planeMatching P hP root q
      (fun v hv => hW (auxiliaryNormalizedBlock_lowerAssignedFace_in_window U s B d q hqd
        (cylHistoryAssignedFootprint_subset H d hqd) hv))
    exact ⟨fun he => hadj.1 (e.injective he), _,
      copies d _ hlift (shift_assigned_mem H (auxiliaryReference_periodic S₀) l d q hqd),
      copies d' _ hlift (shift_assigned_mem H (auxiliaryReference_periodic S₀) l d' q hqd')⟩
  · intro d
    cases d with
    | inl a => exact (h₀ a).2.2
    | inr a => exact (h₁ a).2

end TiltedIsing.Impl.RG
