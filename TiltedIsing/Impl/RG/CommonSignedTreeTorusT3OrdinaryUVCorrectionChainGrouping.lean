-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainPlacementRoundTrip
import Mathlib.Tactic

/-! # Uniqueness of the native occurrence labels of an ordered chain assignment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The three permutations of the original selected and receiving blocks
for a reference placement. The matching and the owner conditions constrain
the labels before the physical coordinates are read. -/
structure PhysicalT3ChainGrouping {n : ℕ} {length : Fin 4 → ℕ}
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1))
    (black : Fin 4 → Bool) (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4)) where
  slots : Equiv.Perm (Fin (n+n+4))
  blackSlots : Equiv.Perm (Fin n)
  whiteSlots : Equiv.Perm (Fin n)
  black_apply : ∀ i, slots (Fin.castAdd 4 (Fin.castAdd n i)) =
    Fin.castAdd 4 (Fin.castAdd n (blackSlots i))
  white_apply : ∀ i, slots (Fin.castAdd 4 (Fin.natAdd n i)) =
    Fin.castAdd 4 (Fin.natAdd n (whiteSlots i))
  receiving_apply : ∀ i, slots (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i)
  matching : ∀ i, blackSlots (jetKernelOneStepHistoryBlackEmbedding H.2.val i) =
    whiteSlots (jetKernelOneStepHistoryWhiteEmbedding H.2.val i)
  owner : ∀ j, a.owner j = label (physicalT3ChainSlotOwner
    (physicalT3ChainGroupedSlots black edge (slots j)))

/-- The actual tree and receiving permutation determine the chain lengths
and the placement of the quadratic children. -/
theorem PhysicalT3ChainGrouping.readPlacement {n : ℕ} {length : Fin 4 → ℕ}
    {label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1)}
    {black : Fin 4 → Bool} {edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n}
    {a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4)}
    {H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex} {π : Equiv.Perm (Fin 4)}
    (group : PhysicalT3ChainGrouping label black edge a H π)
    (tag : Fin (n+1)) (hroot : label none = tag)
    (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
    let recv (l : Fin 4) := a.owner (Fin.natAdd (n+n) (π.symm l))
    let nativeLength (l : Fin 4) := G.dist (recv l) tag
    ∃ h : nativeLength = length,
      physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π =
        (Equiv.cast (congrArg PhysicalT3ReferenceChainVertex h)).trans label :=
  physicalT3_chainPlacement_recovers_label_of_groupedLabels length label black edge a tag hroot hlen
    H π group.slots group.blackSlots group.whiteSlots group.black_apply group.white_apply
    group.receiving_apply group.matching group.owner

/-- Once the children are placed and the chain edges are indexed, the
original selected matching and receiving permutation fix every label. -/
theorem PhysicalT3ChainGrouping.subsingleton {n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4))
    (black : Fin 4 → Bool) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
    let length (l : Fin 4) := G.dist (a.owner (Fin.natAdd (n+n) (π.symm l))) tag
    let label := physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π
    ∀ edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n,
      Subsingleton (PhysicalT3ChainGrouping label black edge a H π) := by
  intro G length label edge
  constructor
  intro g g'
  let B := jetKernelOneStepHistoryBlackEmbedding H.2.val
  let W := jetKernelOneStepHistoryWhiteEmbedding H.2.val
  have hcard : H.1.val.toList.length = n := by
    simpa using wickSpanningTrees_card H.1.property
  have onto (E : Fin H.1.val.toList.length ↪ Fin n) : Function.Surjective E := by
    let e := (finCongr hcard.symm).toEmbedding.trans E
    have h : Function.Surjective e := Finite.injective_iff_surjective.mp e.injective
    intro j
    obtain ⟨i,hi⟩ := h j
    exact ⟨Fin.cast hcard.symm i,hi⟩
  have hIndex (r : PhysicalT3ChainGrouping label black edge a H π) :=
    physicalT3_chainGroupIndex_eq_of_nativeOwners a tag hlen H π black
      r.slots r.blackSlots r.whiteSlots r.black_apply r.white_apply r.matching edge r.owner
  have hb : g.blackSlots = g'.blackSlots := by
    apply Equiv.ext
    intro k
    obtain ⟨i,rfl⟩ := onto B k
    exact (hIndex g i).trans (hIndex g' i).symm
  have hw : g.whiteSlots = g'.whiteSlots := by
    apply Equiv.ext
    intro k
    obtain ⟨i,rfl⟩ := onto W k
    exact (g.matching i).symm.trans ((congrArg (fun p : Equiv.Perm (Fin n) => p (B i)) hb).trans
      (g'.matching i))
  have he : g.slots = g'.slots := by
    apply Equiv.ext
    intro j
    refine j.addCases (fun k => ?_) (fun k => ?_)
    · refine k.addCases (fun i => ?_) (fun i => ?_)
      · rw [g.black_apply,g'.black_apply,hb]
      · rw [g.white_apply,g'.white_apply,hw]
    · rw [g.receiving_apply,g'.receiving_apply]
  cases g
  cases g'
  cases hb
  cases hw
  cases he
  rfl

/-- The child-word equations determine all occurrence labels even when
some of the physical coordinates are equal. -/
theorem physicalT3_chainGrouping_owner_of_word
    {n : ℕ} {length : Fin 4 → ℕ} (black : Fin 4 → Bool)
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (orb : PhysicalT3LabelledCorrectionOrbit length n)
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (degree : ∀ i, (a.words i).length = physicalT3ChainChildDegree orb.1 i+2)
    (e : Equiv.Perm (Fin (n+n+4)))
    (hword : ∀ i j, e ((a.words i).get j) =
      physicalT3ChainChildOrder black edge orb ⟨i,Fin.cast (degree i) j⟩) :
    ∀ j, a.owner j = orb.1 (physicalT3ChainSlotOwner
      (physicalT3ChainGroupedSlots black edge (e j))) := by
  intro j
  obtain ⟨⟨i,k⟩,rfl⟩ := (firstTreeOccurrenceSlot_bijective a).2 j
  change a.owner ((a.words i).get k) = _
  rw [hword, ← physicalT3_chainChildOrder_owner, Equiv.symm_apply_apply]
  exact a.support i _ (List.get_mem ..)

end TiltedIsing.Impl.RG.Packet3
