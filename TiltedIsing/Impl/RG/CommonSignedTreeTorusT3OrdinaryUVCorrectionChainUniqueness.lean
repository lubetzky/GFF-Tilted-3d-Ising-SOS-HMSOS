-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionChainNative
import Mathlib.Tactic

/-! # Uniqueness of the full native deletion history in grouped chain labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem groupedSlots_eq_at_index {q r : ℕ} (h : ContractionHistory q r)
    (σ τ : Equiv.Perm (Fin q))
    (hh : List.map σ (contractionHistoryBlack h) = List.map τ (contractionHistoryWhite h))
    (i : Fin r) :
    σ (jetKernelOneStepHistoryBlackEmbedding h i) =
      τ (jetKernelOneStepHistoryWhiteEmbedding h i) := by
  have hb : i.val < (contractionHistoryBlack h).length := by
    rw [contractionHistoryBlack_length]
    exact i.isLt
  have hw : i.val < (contractionHistoryWhite h).length := by
    rw [contractionHistoryWhite_length]
    exact i.isLt
  have eq := congrArg (fun l : List (Fin q) => l[i.val]?) hh
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hw] at eq
  exact Option.some.inj eq

/-- A full selected matching prescribed by grouped black and white labels
determines the original tree and its native deletion history. -/
theorem physicalT3_wickHistory_eq_of_groupedSlots
    {s q : ℕ} {b w : Fin q → Fin s}
    (v v' : JetKernelOneStepWickHistories b w)
    (hlen : v.1.val.toList.length = q) (hlen' : v'.1.val.toList.length = q)
    (σ τ : Equiv.Perm (Fin q))
    (h : List.map σ (contractionHistoryBlack v.2.val) =
      List.map τ (contractionHistoryWhite v.2.val))
    (h' : List.map σ (contractionHistoryBlack v'.2.val) =
      List.map τ (contractionHistoryWhite v'.2.val)) :
    v = v' := by
  have forward (a a' : JetKernelOneStepWickHistories b w)
      (ha' : a'.1.val.toList.length = q)
      (hh : List.map σ (contractionHistoryBlack a.2.val) =
        List.map τ (contractionHistoryWhite a.2.val))
      (hh' : List.map σ (contractionHistoryBlack a'.2.val) =
        List.map τ (contractionHistoryWhite a'.2.val))
      (i : Fin a.1.val.toList.length) :
      ∃ j : Fin a'.1.val.toList.length,
        jetKernelOneStepHistoryBlackEmbedding a.2.val i =
          jetKernelOneStepHistoryBlackEmbedding a'.2.val j ∧
        jetKernelOneStepHistoryWhiteEmbedding a.2.val i =
          jetKernelOneStepHistoryWhiteEmbedding a'.2.val j := by
    let B := jetKernelOneStepHistoryBlackEmbedding a'.2.val
    let E := (finCongr ha'.symm).toEmbedding.trans B
    have hs : Function.Surjective E := Finite.injective_iff_surjective.mp E.injective
    obtain ⟨j, hj⟩ := hs (jetKernelOneStepHistoryBlackEmbedding a.2.val i)
    let j' := Fin.cast ha'.symm j
    have hblack : jetKernelOneStepHistoryBlackEmbedding a.2.val i =
        jetKernelOneStepHistoryBlackEmbedding a'.2.val j' := hj.symm
    refine ⟨j', hblack, τ.injective ?_⟩
    exact (groupedSlots_eq_at_index a.2.val σ τ hh i).symm.trans
      ((congrArg σ hblack).trans (groupedSlots_eq_at_index a'.2.val σ τ hh' j'))
  exact physicalT3_wickHistory_eq_of_selectedPairs_eq v v' (forward v v' hlen' h h')
    (forward v' v hlen h' h)

/-- For a fixed native family, the grouped matching, internal tuple and
receiving permutation recover the complete production address. -/
theorem physicalT3_chainProduction_eq_of_groupedSlots
    {r n t : ℕ} {a : GaussianOccurrenceFamily (Fin (r+1)) (n+n+t)}
    {S : Finset (Fin (n+n) → JetLeg × Pt)}
    (v v' : PhysicalT3ProductionVertex a [] S) (σ τ : Equiv.Perm (Fin n))
    (hr : r = n)
    (hπ : v.2.1 = v'.2.1) (hz : v.2.2.1.val = v'.2.2.1.val)
    (h : List.map σ (contractionHistoryBlack v.2.2.2.2.val) =
      List.map τ (contractionHistoryWhite v.2.2.2.2.val))
    (h' : List.map σ (contractionHistoryBlack v'.2.2.2.2.val) =
      List.map τ (contractionHistoryWhite v'.2.2.2.2.val)) :
    v = v' := by
  subst r
  have hh : v.2.2.2 = v'.2.2.2 :=
    physicalT3_wickHistory_eq_of_groupedSlots v.2.2.2 v'.2.2.2
      (by simpa using wickSpanningTrees_card v.2.2.2.1.property)
      (by simpa using wickSpanningTrees_card v'.2.2.2.1.property) σ τ h h'
  have hf : v.1 = v'.1 := funext fun i => Fin.elim0 i
  exact Prod.ext hf (Prod.ext hπ (Prod.ext (Subtype.ext hz) hh))

end TiltedIsing.Impl.RG.Packet3
