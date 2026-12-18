-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainReadback
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainSupport
import Mathlib.Tactic

/-! # The occurrence readback on the colour-preserving native carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Group the selected occurrences of an arbitrary supported native
row by the recovered chain edges. The receiving permutation remains
literal, and the native owners agree with the reference chain layout. -/
theorem physicalT3_taggedQuartic_groupedLabels_of_colorSupport
    {n : ℕ} {a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4)}
    {F : PhysicalT3PlaneShellCutoff} (v : PhysicalT3ProductionVertex a [] (F.internal n))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (α : Fin 4 → JetLeg) (x : Fin 4 → Pt)
    (hcol : physicalT3QuarticCorrectionColorSupport v tag α x) :
    let H := v.2.2.2
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
    let recv (l : Fin 4) := a.owner (Fin.natAdd (n+n) (v.2.1.symm l))
    let length (l : Fin 4) := G.dist (recv l) tag
    let place := physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 v.2.1
    let black (l : Fin 4) := decide ((α l).1.val % 2 = 0)
    ∀ edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n,
      ∃ (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n)),
        (∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i))) ∧
        (∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i))) ∧
        (∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (v.2.1 i)) ∧
        (∀ i, σ (jetKernelOneStepHistoryBlackEmbedding H.2.val i) =
          τ (jetKernelOneStepHistoryWhiteEmbedding H.2.val i)) ∧
        (∀ s c, decide ((physicalT3PlaneOccurrences α x v
          (e.symm (physicalT3ChainGroupedLabels edge (.inr (s,c))))).1.1.val % 2 = 0) = c) ∧
        ∀ j, a.owner j = place (physicalT3ChainSlotOwner
          (physicalT3ChainGroupedSlots black edge (e j))) := by
  intro H G recv length place black edge
  let step := physicalT3_taggedQuartic_chainEdge a tag hlen H.1.property H.2 v.2.1
  let B := jetKernelOneStepHistoryBlackEmbedding H.2.val
  let W := jetKernelOneStepHistoryWhiteEmbedding H.2.val
  obtain ⟨e,σ,τ,hB,hW,hE,hpair⟩ :=
    physicalT3_chainGroupLabels_of_fullHistory H.2.val (step.symm.trans edge) v.2.1
  refine ⟨e,σ,τ,hB,hW,hE,fun i => (hpair i).1.trans (hpair i).2.symm,?_⟩
  let lab := (physicalT3ChainGroupedLabels edge).trans e.symm
  let owner := place.symm ∘ a.owner
  let occ := physicalT3PlaneOccurrences α x v
  let color (j : Fin (n+n+4)) := decide ((occ j).1.1.val % 2 = 0)
  have hblack s : lab (.inr (s,true)) = Fin.castAdd 4 (Fin.castAdd n (B (step s))) := by
    apply e.injective
    rw [hB]
    change _ = Fin.castAdd 4 (Fin.castAdd n (σ (B (step s))))
    have hh : σ (B (step s)) = edge s := by
      rw [(hpair (step s)).1]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hh]
    exact e.apply_symm_apply _
  have hwhite s : lab (.inr (s,false)) = Fin.castAdd 4 (Fin.natAdd n (W (step s))) := by
    apply e.injective
    rw [hW]
    have hh : τ (W (step s)) = edge s := by
      rw [(hpair (step s)).2]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [hh]
    exact e.apply_symm_apply _
  have hexternal l : lab (.inl l) = Fin.natAdd (n+n) (v.2.1.symm l) := by
    apply e.injective
    rw [hE, Equiv.apply_symm_apply]
    exact e.apply_symm_apply _
  have hrecv l : owner (lab (.inl l)) = physicalT3ReferenceChainReceiving length l := by
    rw [hexternal]
    apply place.injective
    change place (place.symm (recv l)) = _
    rw [Equiv.apply_symm_apply]
    exact (physicalT3_taggedQuartic_chainPlacement_receiving a tag hlen H.1.property H.2 v.2.1 l).symm
  have hbound (i : Fin H.1.val.toList.length) :
      i.val < ((contractionHistoryBlack H.2.val).zip (contractionHistoryWhite H.2.val)).length := by
    simpa only [List.length_zip, contractionHistoryBlack_length, contractionHistoryWhite_length,
      min_self] using i.isLt
  have hmem (i : Fin H.1.val.toList.length) :
      (B i,W i) ∈ (contractionHistoryBlack H.2.val).zip (contractionHistoryWhite H.2.val) := by
    apply List.mem_iff_get.mpr
    refine ⟨⟨i.val,hbound i⟩,?_⟩
    simp only [List.get_eq_getElem, List.getElem_zip, B, W, jetKernelOneStepHistoryBlackEmbedding,
      jetKernelOneStepHistoryWhiteEmbedding, Function.Embedding.coeFn_mk, Fin.val_cast]
  have hcolor s c : color (lab (.inr (s,c))) = c := by
    have hc := hcol.1 _ (hmem (step s))
    cases c
    · rw [hwhite]
      change decide ((Fin.append v.2.2.1.val (fun i => (α (v.2.1 i),x (v.2.1 i)))
        (Fin.castAdd 4 (Fin.natAdd n (W (step s))))).1.1.val % 2 = 0) = false
      rw [Fin.append_left, hc.2]
      rfl
    · rw [hblack]
      change decide ((Fin.append v.2.2.1.val (fun i => (α (v.2.1 i),x (v.2.1 i)))
        (Fin.castAdd 4 (Fin.castAdd n (B (step s))))).1.1.val % 2 = 0) = true
      rw [Fin.append_left, hc.1]
      rfl
  have hu s : (some s : PhysicalT3ReferenceChainVertex length) ≠
      physicalT3ReferenceChainParent (some s) := by
    obtain ⟨l,j⟩ := s
    rw [physicalT3ReferenceChainParent]
    split_ifs with hj
    · exact Option.some_ne_none _
    · intro he
      have hh := congrArg (fun s : Σ l : Fin 4, Fin (length l) => s.2.val) (Option.some.inj he)
      change j.val = j.val - 1 at hh
      omega
  let forward (s : Σ l : Fin 4, Fin (length l)) :=
    decide (owner (lab (.inr (s,true))) = physicalT3ReferenceChainParent (some s))
  have hown s c : owner (lab (.inr (s,c))) =
      if c = forward s then physicalT3ReferenceChainParent (some s) else some s := by
    have ht := physicalT3_taggedQuartic_chainPlacement_edge a tag hlen H v.2.1 s
    have hb : a.blackVertex (B (step s)) = a.owner (lab (.inr (s,true))) := by rw [hblack]; rfl
    have hw : a.whiteVertex (W (step s)) = a.owner (lab (.inr (s,false))) := by rw [hwhite]; rfl
    rw [hb, hw] at ht
    have hp := Sym2.eq_iff.mp ht
    have read (j : Fin (n+n+4)) (w : PhysicalT3ReferenceChainVertex length)
        (hw : a.owner j = place w) : owner j = w := by
      exact (congrArg place.symm hw).trans (place.symm_apply_apply w)
    rcases hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have h₁' : owner (lab (.inr (s,true))) = some s := read _ _ h₁
      have h₂' : owner (lab (.inr (s,false))) = physicalT3ReferenceChainParent (some s) := read _ _ h₂
      cases c <;> simp [forward, h₁', h₂', hu s]
    · have h₁' : owner (lab (.inr (s,true))) = physicalT3ReferenceChainParent (some s) := read _ _ h₁
      have h₂' : owner (lab (.inr (s,false))) = some s := read _ _ h₂
      cases c <;> simp [forward, h₁', h₂']
  have hquad (i j : Fin (n+n+4)) (he : owner i = owner j) (ht : owner i ≠ none) (hn : i ≠ j) :
      color i ≠ color j := by
    let k := a.owner i
    have hj' : a.owner j = k := place.symm.injective he.symm
    have hk : k ≠ tag := fun hk => ht (show place.symm k = none from
      (hk.trans (show tag = place none from rfl)) ▸ place.symm_apply_apply none)
    obtain ⟨l,hl⟩ := List.mem_iff_get.mp ((firstTreeOccurrence_mem_word_iff a i k).mpr rfl)
    obtain ⟨m,hm⟩ := List.mem_iff_get.mp ((firstTreeOccurrence_mem_word_iff a j k).mpr hj')
    have hf : l ≠ m := fun h => hn (hl.symm.trans ((congrArg (a.words k).get h).trans hm))
    have hp := hcol.2 k hk l m hf
    change (occ ((a.words k).get l)).1.1.val % 2 ≠ (occ ((a.words k).get m)).1.1.val % 2 at hp
    rw [hl,hm] at hp
    change decide ((occ i).1.1.val % 2 = 0) ≠ decide ((occ j).1.1.val % 2 = 0)
    intro h
    have heq := Bool.eq_iff_iff.mp h
    simp only [decide_eq_true_eq] at heq
    by_cases hi : (occ i).1.1.val % 2 = 0
    · exact hp (hi.trans (heq.mp hi).symm)
    · have hs := fun hj => hi (heq.mpr hj)
      omega
  have hc := physicalT3_chainEdgeColor_eq_receiving length lab color owner forward lab.injective
    hcolor hown hrecv hquad
  have hf (s : Σ l : Fin 4, Fin (length l)) : forward s = black s.1 := by
    rw [hc, hexternal]
    change decide ((Fin.append v.2.2.1.val (fun i => (α (v.2.1 i),x (v.2.1 i)))
      (Fin.natAdd (n+n) (v.2.1.symm s.1))).1.1.val % 2 = 0) = black s.1
    rw [Fin.append_right, Equiv.apply_symm_apply]
  refine ⟨hcolor,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := lab.surjective j
  apply place.symm.injective
  rw [Equiv.symm_apply_apply]
  change owner (lab k) = physicalT3ChainSlotOwner
    (physicalT3ChainGroupedSlots black edge (e (e.symm (physicalT3ChainGroupedLabels edge k))))
  rw [Equiv.apply_symm_apply]
  have hk : physicalT3ChainGroupedSlots black edge (physicalT3ChainGroupedLabels edge k) =
      physicalT3ChainOccurrenceSlots length black k :=
    congrArg (physicalT3ChainOccurrenceSlots length black) ((physicalT3ChainGroupedLabels edge).symm_apply_apply k)
  rw [hk]
  rcases k with l | ⟨s,c⟩
  · rw [hrecv, physicalT3_chainOccurrenceSlots_receiving, physicalT3_chainReceivingSlot_owner]
  · rw [hown, hf, physicalT3_chainOccurrenceSlots_contracted, physicalT3_chainContractedSlot_owner]

/-- A native coordinate reordering that preserves owners and the
selected matching must use the edge order recovered by the chain map.
This prevents a second assignment of the same labelled selected pair
when physical values coincide. -/
theorem physicalT3_chainGroupIndex_eq_of_nativeOwners
    {n : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (π : Equiv.Perm (Fin 4))
    (black : Fin 4 → Bool) (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hpair : ∀ i, σ (jetKernelOneStepHistoryBlackEmbedding H.2.val i) =
      τ (jetKernelOneStepHistoryWhiteEmbedding H.2.val i)) :
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
    let recv (l : Fin 4) := a.owner (Fin.natAdd (n+n) (π.symm l))
    let length (l : Fin 4) := G.dist (recv l) tag
    let place := physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 π
    let step := physicalT3_taggedQuartic_chainEdge a tag hlen H.1.property H.2 π
    ∀ edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n,
      (∀ j, a.owner j = place (physicalT3ChainSlotOwner
        (physicalT3ChainGroupedSlots black edge (e j)))) →
      ∀ i, σ (jetKernelOneStepHistoryBlackEmbedding H.2.val i) = edge (step.symm i) := by
  intro G recv length place step edge howner i
  let B := jetKernelOneStepHistoryBlackEmbedding H.2.val
  let W := jetKernelOneStepHistoryWhiteEmbedding H.2.val
  let s : Σ l : Fin 4, Fin (length l) := edge.symm (σ (B i))
  let parent := physicalT3ReferenceChainParent (length := length)
  have hs : edge s = σ (B i) := edge.apply_symm_apply _
  have hmatch : σ (B i) = τ (W i) := hpair i
  have hb : a.blackVertex (B i) = place (if true = black s.1 then parent (some s) else some s) := by
    change a.owner (Fin.castAdd 4 (Fin.castAdd n (B i))) = _
    rw [howner, hB, ← hs]
    exact congrArg place ((congrArg physicalT3ChainSlotOwner
      (physicalT3_chainGroupedSlots_contracted black edge s true)).trans
      (physicalT3_chainContractedSlot_owner black s true))
  have hw : a.whiteVertex (W i) = place (if false = black s.1 then parent (some s) else some s) := by
    change a.owner (Fin.castAdd 4 (Fin.natAdd n (W i))) = _
    rw [howner, hW, ← hmatch, ← hs]
    exact congrArg place ((congrArg physicalT3ChainSlotOwner
      (physicalT3_chainGroupedSlots_contracted black edge s false)).trans
      (physicalT3_chainContractedSlot_owner black s false))
  have hends : s(a.blackVertex (B i),a.whiteVertex (W i)) = s(place (some s), place (parent (some s))) := by
    rw [hb,hw]
    cases h : black s.1
    · simp [h]
    · simpa only [h, Bool.false_eq_true, eq_self_iff_true, ite_true, ite_false] using
        (Sym2.eq_swap : s(place (parent (some s)),place (some s)) = s(place (some s),place (parent (some s))))
  have he := physicalT3_taggedQuartic_chainPlacement_edge a tag hlen H π s
  have hselected k := jetKernelOneStep_history_embedding_endpoints H.1.val.toList
    a.blackVertex a.whiteVertex H.2.val (Finset.mem_filter.mp H.2.property).2 k
  have hEq : H.1.val.toList.get i = H.1.val.toList.get (step s) :=
    forestPair_endpoints_injective ((hselected i).symm.trans
      (hends.trans (he.symm.trans (hselected (step s)))))
  have hi := H.1.val.nodup_toList.injective_get hEq
  exact hs.symm.trans (congrArg edge ((step.symm_apply_apply s).symm.trans (congrArg step.symm hi.symm)))

end TiltedIsing.Impl.RG.Packet3
