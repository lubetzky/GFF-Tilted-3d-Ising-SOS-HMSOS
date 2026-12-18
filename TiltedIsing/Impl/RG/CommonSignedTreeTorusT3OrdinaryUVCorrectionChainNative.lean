-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainChildOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainEdges
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullPairReadback
import Mathlib.Tactic

/-! # The native selection of a labelled family of four correction chains -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private def labelledNonroot {length : Fin 4 → ℕ} {n : ℕ}
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1)) :
    (Σ l : Fin 4, Fin (length l)) ≃ {i : Fin (n+1) // i ≠ label none} where
  toFun s := ⟨label (some s), fun h => Option.some_ne_none _ (label.injective h)⟩
  invFun i := (label.symm i.val).get (by
    cases h : label.symm i.val with
    | none => exact (i.property ((label.symm_apply_eq).mp h)).elim
    | some s => rfl)
  left_inv s := by simp
  right_inv i := by
    apply Subtype.ext
    change label (some ((label.symm i.val).get _)) = i.val
    rw [Option.some_get, Equiv.apply_symm_apply]

/-- The edges of the native tree can be enumerated by their reference
compensator children, independently of coincidences among the physical
coordinates. -/
theorem physicalT3_referenceChainTree_edgeOrder {n : ℕ} (length : Fin 4 → ℕ)
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1)) :
    ∃ (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
      (step : Fin S.toList.length ≃ (Σ l : Fin 4, Fin (length l))),
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
        (fun e => e.1.2) S
      (∀ l, G.dist (label (physicalT3ReferenceChainReceiving length l)) (label none)
        = length l) ∧
      ∀ i : Fin S.toList.length, s((S.toList.get i).1.1, (S.toList.get i).1.2) =
        s(label (some (step i)), label (physicalT3ReferenceChainParent (some (step i)))) := by
  obtain ⟨S,hS,hd,hparent⟩ := physicalT3_referenceChainTree length label
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
    (fun e => e.1.2) S
  let ht : G.IsTree := wickSpanningTrees_isTree hS
  let parentEdge := Equiv.ofBijective (renormalizedAnchorParentEdge G ht.connected (label none))
    (renormalizedAnchorParentEdge_bijective G ht (label none))
  let E := labelledNonroot label
  let step := (physicalT3WickEdgeOrder S).trans (parentEdge.symm.trans E.symm)
  refine ⟨S,hS,step,hd, fun i => ?_⟩
  have he : parentEdge (E (step i)) = physicalT3WickEdgeOrder S i := by
    simp only [step, Equiv.trans_apply, Equiv.apply_symm_apply]
  have he' := congrArg Subtype.val he
  change s(label (some (step i)), renormalizedAnchorParent G ht.connected (label none)
    (E (step i))) = s((S.toList.get i).1.1, (S.toList.get i).1.2) at he'
  rw [hparent] at he'
  have hval : (E (step i)).val = label (some (step i)) := rfl
  simpa only [Function.comp_apply, hval, Equiv.symm_apply_apply] using he'.symm

/-- After canonical occurrence enumeration, the actual native deletion
history selects exactly the two indicated slots of each reference edge.
The signed physical vertex factor is read in the original grouped
occurrence labels. -/
theorem physicalT3_chainVertex_of_groupedLabels
    {n : ℕ} (length : Fin 4 → ℕ) (black : Fin 4 → Bool)
    (edge : (Σ l : Fin 4, Fin (length l)) ≃ Fin n)
    (label : PhysicalT3ReferenceChainVertex length ≃ Fin (n+1))
    (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (hlen : ∀ i, (a.words i).length = if i = label none then 4 else 2)
    (F : PhysicalT3PlaneShellCutoff) (full : Fin (n+n+4) → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (e : Equiv.Perm (Fin (n+n+4))) (σ τ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin 4))
    (hB : ∀ i, e (Fin.castAdd 4 (Fin.castAdd n i)) = Fin.castAdd 4 (Fin.castAdd n (σ i)))
    (hW : ∀ i, e (Fin.castAdd 4 (Fin.natAdd n i)) = Fin.castAdd 4 (Fin.natAdd n (τ i)))
    (hE : ∀ i, e (Fin.natAdd (n+n) i) = Fin.natAdd (n+n) (π i))
    (howner : ∀ j, a.owner j =
      label (physicalT3ChainSlotOwner (physicalT3ChainGroupedSlots black edge (e j))))
    (hz : (fun i : Fin (n+n) => full (e (Fin.castAdd 4 i))) ∈ F.internal n) :
    let ext (i : Fin 4) := full (Fin.natAdd (n+n) i)
    ∃ v : PhysicalT3ProductionVertex a [] (F.internal n),
      v.2.1 = π ∧
      v.2.2.1.val = (fun j => full (e (Fin.castAdd 4 j))) ∧
      (∀ l, (forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1)
        (fun e => e.1.2) v.2.2.2.1.val).dist
          (a.owner (Fin.natAdd (n+n) (π.symm l))) (label none) = length l) ∧
      List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
        List.map τ (contractionHistoryWhite v.2.2.2.2.val) ∧
      (∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
        full (e ((a.words i).get j))) ∧
      (physicalT3PlaneVertexFactor g v =
        ((n+1).factorial : ℂ)⁻¹ * ((Nat.factorial 4 : ℂ) * (Nat.factorial 2 : ℂ)^n)⁻¹ *
          ((((e * gaussianOccurrencePermutation _ a.partition).sign : ℂ)) *
            Grassmann.pairNormalization n) *
          ∏ i : Fin n, g (full (Fin.castAdd 4 (Fin.castAdd n i)))
            (full (Fin.castAdd 4 (Fin.natAdd n i)))) := by
  intro ext
  obtain ⟨S,hS,step,hdepth,hstep⟩ := physicalT3_referenceChainTree_edgeOrder length label
  have hn : S.toList.length = n := by simpa using wickSpanningTrees_card hS
  let ρ := (finCongr hn.symm).trans (step.trans edge)
  have hedge (i : Fin S.toList.length) :
      s(a.blackVertex (σ.symm (ρ (Fin.cast hn i))), a.whiteVertex (τ.symm (ρ (Fin.cast hn i)))) =
        s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
    let k := ρ (Fin.cast hn i)
    have hk : k = edge (step i) := by simp [k, ρ]
    change s(a.owner (Fin.castAdd 4 (Fin.castAdd n (σ.symm k))),
      a.owner (Fin.castAdd 4 (Fin.natAdd n (τ.symm k)))) = _
    rw [howner, howner, hB, hW, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hk]
    rw [show physicalT3ChainGroupedSlots black edge (Fin.castAdd 4 (Fin.castAdd n (edge (step i)))) =
        physicalT3ChainContractedSlot length black (step i) true from
        physicalT3_chainGroupedSlots_contracted black edge _ true,
      show physicalT3ChainGroupedSlots black edge (Fin.castAdd 4 (Fin.natAdd n (edge (step i)))) =
        physicalT3ChainContractedSlot length black (step i) false from
        physicalT3_chainGroupedSlots_contracted black edge _ false,
      physicalT3_chainContractedSlot_owner, physicalT3_chainContractedSlot_owner, hstep]
    cases black (step i).1 <;> split_ifs <;> first | contradiction | rfl | exact Sym2.eq_swap
  obtain ⟨v,hπ,hz',hS',hpairs,hword,hweight⟩ :=
    physicalT3_fullCorrectionVertex_with_pairs_of_edges a (label none) hlen F full g e σ τ π
      hB hW hE S hS hn ρ hedge hz
  refine ⟨v,hπ,hz',?_,hpairs,hword,hweight⟩
  intro l
  rw [hS', howner, hE, π.apply_symm_apply, physicalT3_chainGroupedSlots_receiving,
    physicalT3_chainReceivingSlot_owner]
  exact hdepth l

end TiltedIsing.Impl.RG.Packet3
