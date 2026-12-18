-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainAssignment
import Mathlib.Tactic

/-! # Reading the complete labelled chain assignment of a supported correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The tagged primitive has four slots and each link child has two. -/
theorem physicalT3_chainChildDegree_add_two {n : ℕ} {r : Fin 4 → ℕ}
    (p : PhysicalT3ReferenceChainVertex r ≃ Fin (n+1)) (i : Fin (n+1)) :
    physicalT3ChainChildDegree p i + 2 = if i = p none then 4 else 2 := by
  unfold physicalT3ChainChildDegree
  by_cases hi : i = p none
  · simp [hi]
  · have hne : p.symm i ≠ none := fun he => hi (p.symm_apply_eq.mp he)
    cases he : p.symm i with
    | none => exact (hne he).elim
    | some st => simp [hi]

/-- Recover all chain coordinates and the full child placement from a
supported native row with its original section occurrences. -/
theorem physicalT3_chainPlacementMatches_exists {ι : Type*} (coord : ι → JetLeg × Pt)
    (inj : Function.Injective coord) (output : Fin 4 → ι)
    {n : ℕ} (a : GaussianOccurrenceFamily (Fin (n+1)) (n+n+4))
    (F : PhysicalT3PlaneShellCutoff) (v : PhysicalT3ProductionVertex a [] (F.internal n))
    (tag : Fin (n+1)) (hlen : ∀ i, (a.words i).length = if i = tag then 4 else 2)
    (coords : Fin (n+n+4) → ι) :
    let color (i : ι) := decide ((coord i).1.1.val % 2 = 0)
    let A := Prod.fst ∘ coord ∘ output
    let X := Prod.snd ∘ coord ∘ output
    (∀ j, physicalT3PlaneOccurrences A X v j = coord (coords j)) →
    physicalT3QuarticCorrectionColorSupport v tag A X →
    ∃ b, PhysicalT3ChainPlacementMatches color output a v.2.2.2 v.2.1 tag coords b := by
  intro color A X hcoords hcol
  let H := v.2.2.2
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (n+1)) => e.1.1) (fun e => e.1.2) H.1.val
  let length (l : Fin 4) := G.dist (a.owner (Fin.natAdd (n+n) (v.2.1.symm l))) tag
  let r : PhysicalT3ChainLengths n := ⟨length,
    physicalT3_taggedQuartic_chainLength_sum a tag hlen H.1.property H.2 v.2.1⟩
  let edge := physicalT3ChainLinkOrder r
  let place := physicalT3_taggedQuartic_chainPlacement a tag hlen H.1.property H.2 v.2.1
  let black := color ∘ output
  obtain ⟨e,σ,τ,hB,hW,hE,hpair,hcolor,howner⟩ :=
    physicalT3_taggedQuartic_groupedLabels_of_colorSupport (F := F) v tag hlen A X hcol edge
  have hd (i : Fin (n+1)) : (a.words i).length = physicalT3ChainChildDegree place i+2 := by
    rw [physicalT3_chainChildDegree_add_two, hlen]
    rfl
  obtain ⟨p,hword,_⟩ := physicalT3_chainChildOrder_existsUnique_of_groupedOwner
    place black edge a hd e howner
  let grouped := physicalT3ChainGroupedSlots black edge
  let decoded := coords ∘ e.symm ∘ grouped.symm
  let equiv := physicalT3ChainSlotValueEquiv length black (ι := ι)
  let vword := equiv.symm decoded
  have hdecoded : physicalT3ChainSlotValue length black vword.1 vword.2 = decoded :=
    equiv.apply_symm_apply decoded
  have hrecv (l : Fin 4) : decoded (physicalT3ChainReceivingSlot length black l) = output l := by
    have h₁ := physicalT3_chainGroupedSlots_receiving black edge l
    have h₂ : e.symm (Fin.natAdd (n+n) l) = Fin.natAdd (n+n) (v.2.1.symm l) := by
      apply e.injective
      rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply]
    have ho : decoded (physicalT3ChainReceivingSlot length black l) =
        coords (Fin.natAdd (n+n) (v.2.1.symm l)) :=
      congrArg (coords ∘ e.symm) ((congrArg grouped.symm h₁).symm.trans
        (grouped.symm_apply_apply _)) |>.trans (congrArg coords h₂)
    rw [ho]
    apply inj
    rw [← hcoords]
    change Fin.append v.2.2.1.val (fun i => coord (output (v.2.1 i)))
      (Fin.natAdd (n+n) (v.2.1.symm l)) = _
    rw [Fin.append_right, Equiv.apply_symm_apply]
  have hcontract (s : Σ l : Fin 4, Fin (length l)) (c : Bool) :
      color (decoded (physicalT3ChainContractedSlot length black s c)) = c := by
    rw [← physicalT3_chainGroupedSlots_contracted black edge s c]
    change color (coords (e.symm (grouped.symm (grouped _)))) = c
    rw [Equiv.symm_apply_apply]
    have he := congrArg (fun a : JetLeg × Pt => decide (a.1.1.val % 2 = 0))
      (hcoords (e.symm (physicalT3ChainGroupedLabels edge (.inr (s,c)))))
    cases c <;> exact he.symm.trans (hcolor s _)
  obtain ⟨hstart,hpath⟩ := physicalT3_chainSlotValue_color_of_groupedLabels length black color decoded
    hcontract (fun l => congrArg color (hrecv l))
  have hterminal (l : Fin 4) :
      Fin.cons (α := fun _ => ι) (vword.1 l) (Prod.snd ∘ vword.2 l) (Fin.last (length l)) = output l := by
    rw [← physicalT3_chainSlotValue_moving length black]
    change physicalT3ChainSlotValue length black vword.1 vword.2
      (physicalT3ChainReceivingSlot length black l) = _
    rw [hdecoded, hrecv]
  let b : PhysicalT3ChainAssignment color output length :=
    ⟨vword.1,vword.2,fun l j => (hstart l).symm ▸ hpath l j,hterminal⟩
  let g : PhysicalT3ChainGrouping place black edge a H v.2.1 :=
    ⟨e,σ,τ,hB,hW,hE,hpair,howner⟩
  refine ⟨⟨r,b,place,p⟩, ?_⟩
  unfold PhysicalT3ChainPlacementMatches
  exact ⟨rfl,hd,g,hword,hdecoded.symm⟩

end TiltedIsing.Impl.RG.Packet3
