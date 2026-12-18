-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainNative
import Mathlib.Tactic

/-! # Native production rows of the two-compensator chain -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem whiteTwoCompensator_labelData
    (k : WhiteTwoCompensatorOrder) (leg : Fin 8 → JetLeg)
    (hB : ∀ j : Fin 8, j.val < 2 → (leg j).1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (leg j).1.val % 2 ≠ 0) :
    let d := (physicalT3WhiteTwoCompensatorDatum k leg hB hW).val
    let slot (i : Fin 3) (j : Fin (d.family.words i).length) :=
      whiteTwoCompensatorOrderedSlots k ⟨i, Fin.cast (d.length i) j⟩
    (∀ i, d.mask i (leg ∘ slot i)) ∧
    ∃ e : Fin (d.pairs+d.pairs+d.external) ≃ Fin 8,
      (∀ i j, e ((d.family.words i).get j) = slot i j) ∧
      (∀ j, d.family.owner j = ((whiteTwoCompensatorOrderedSlots k).symm (e j)).1) ∧
      (∀ i : Fin d.pairs,
        quarticCorrectionBlockRole 2 (e (Fin.castAdd d.external (Fin.castAdd d.pairs i))) = .fastBlack) ∧
      (∀ i : Fin d.pairs,
        quarticCorrectionBlockRole 2 (e (Fin.castAdd d.external (Fin.natAdd d.pairs i))) = .fastWhite) ∧
      (∀ i : Fin d.external,
        quarticCorrectionBlockRole 2 (e (Fin.natAdd (d.pairs+d.pairs) i)) = .external) := by
  unfold physicalT3WhiteTwoCompensatorDatum whiteTwoCompensatorOrderedSlots
  constructor
  · intro i
    apply physicalT3_quarticCorrectionDatum_mask
  · apply physicalT3_quarticCorrectionDatum_occurrenceEquiv

private theorem maskedChildWords_of_occurrences {r : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    {S : Finset (Fin (d.pairs+d.pairs) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex d.family [] S)
    (ext : Fin d.external → JetLeg × Pt) (full : Fin 8 → JetLeg × Pt)
    (label : Fin (d.pairs+d.pairs+d.external) → Fin 8)
    (slot : (i : Fin (r+1)) → Fin (d.family.words i).length → Fin 8)
    (hY : physicalT3PlaneOccurrences (Prod.fst ∘ ext) (Prod.snd ∘ ext) v = full ∘ label)
    (hslot : ∀ i j, label ((d.family.words i).get j) = slot i j)
    (hmask : ∀ i, d.mask i (Prod.fst ∘ full ∘ slot i)) :
    ∀ i, d.mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i) ∧
      ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j = full (slot i j) := by
  intro i
  have hy (j : Fin (d.family.words i).length) :
      physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j = full (slot i j) :=
    (congrFun hY ((d.family.words i).get j)).trans (congrArg full (hslot i j))
  refine ⟨?_, hy⟩
  have hf : Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i =
      Prod.fst ∘ full ∘ slot i := funext fun j => congrArg Prod.fst (hy j)
  exact hf.symm ▸ hmask i

/-- On one enlargement of the physical cut, every labelled three-child
order is realized with the prescribed native path, complete internal
tuple and receiving permutation. Each child is tested against its
actual native mask. -/
theorem physicalT3_whiteTwoCompensator_addresses_on_cut
    (F : PhysicalT3PlanePrefixCutoff) (full : Fin 8 → JetLeg × Pt)
    (hB : ∀ j : Fin 8, j.val < 2 → (full j).1.1.val % 2 = 0)
    (hW : ∀ j : Fin 8, 2 ≤ j.val → j.val < 4 → (full j).1.1.val % 2 ≠ 0) :
    let D (k : WhiteTwoCompensatorOrder) :=
      physicalT3WhiteTwoCompensatorDatum k (Prod.fst ∘ full) hB hW
    ∃ G : PhysicalT3PlanePrefixCutoff,
      F.correction.branch ⊆ G.correction.branch ∧
      (∀ q, F.correction.internal q ⊆ G.correction.internal q) ∧
      ∀ k, let d := (D k).val
        let ext (i : Fin d.external) := full (Fin.natAdd 4 (Fin.cast (D k).property.2 i))
        (⟨1,d⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ G.correction.branch ∧
        ∃ v : PhysicalT3ProductionVertex d.family [] (G.correction.internal d.pairs),
          v.2.2.2.1.val = firstTreeEdgeSetRelabel
            (whiteTwoCompensatorChildRole k.1 k.2.1).symm whiteTwoCompensatorEdges ∧
          ∀ i, d.mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i) ∧
            ∀ j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
              full (whiteTwoCompensatorOrderedSlots k ⟨i, Fin.cast ((d.length i).trans
                (show d.degree i + 2 = whiteTwoCompensatorDegree k.1 k.2.1 i + 2 from rfl)) j⟩) := by
  intro D
  obtain ⟨G,hBr,hInt,hD,hZ⟩ := physicalT3_whiteTwoCompensator_cutCover F full hB hW
  refine ⟨G,hBr,hInt,?_⟩
  intro k d ext
  have hq : d.pairs = 2 := (D k).property.1
  have hn : d.external = 4 := (D k).property.2
  obtain ⟨hm, e, hword, howner, hblack, hwhite, hrecv⟩ :=
    whiteTwoCompensator_labelData k (Prod.fst ∘ full) hB hW
  obtain ⟨σ,τ,π,hσ,hτ,hπ⟩ := quarticCorrectionLabelBlocks hq hn e hblack hwhite hrecv
  obtain ⟨hist,HH⟩ := physicalT3_whiteTwoCompensatorHistory_of_labels
    hq d.family k e σ τ howner hσ hτ
  have hlabels (i : Fin (d.pairs+d.pairs)) : (e (Fin.castAdd d.external i)).val < 4 := by
    refine Fin.addCases (m := d.pairs) (n := d.pairs) ?_ ?_ i
    · intro j
      have hb : (Fin.castAdd 4 (Fin.castAdd 2 (σ j))).val < 4 :=
        (σ j).isLt.trans (by decide)
      exact (congrArg (fun l : Fin 8 => l.val) (hσ j)).symm ▸ hb
    · intro j
      have hw : (Fin.castAdd 4 (Fin.natAdd 2 (τ j))).val < 4 := by
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have := (τ j).isLt
        omega
      exact (congrArg (fun l : Fin 8 => l.val) (hτ j)).symm ▸ hw
  obtain ⟨v, _, hvH, hvY, _⟩ :=
    physicalT3_quarticCorrectionAddress_of_labels (q := 2) d e π hπ hn full G.correction hist (hZ k e hlabels)
  refine ⟨hD k, v, ?_, ?_⟩
  · rw [hvH]
    exact HH
  · exact maskedChildWords_of_occurrences d v ext full e _ hvY hword hm

end TiltedIsing.Impl.RG.Packet3
