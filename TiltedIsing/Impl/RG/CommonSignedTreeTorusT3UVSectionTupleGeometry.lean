-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerDistance
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWalkBound
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots
public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Tactic

/-! # The geometry of a native tuple history

For a native tuple history, the root-centred owner distance of a support vertex of a primitive is
at most that of any given support vertex of any primitive, plus the registered internal lengths of
all primitives and the total selected length (`UVNativeTupleHistory.ownerDist_le_of_mem_support`).
The distance is propagated along a path of the spanning tree (`path_cost_bound`): inside a primitive
it moves by at most the registered connecting length of the planar lift, and across a selected line
by at most the shortest representative of the displacement of the endpoint sites
(`uvSectionOwnerDist_le_shortestLine`). The owners of the black and white slot of a line are the
endpoints of the corresponding tree edge (`UVNativeTupleHistory.line_owners_eq`; Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

section Tuple

variable {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
  {P : Fin (k+1) → TorusFirstTreesInput T J}

/-- The black slot of the selected line `l` of a native tuple history. -/
@[expose] noncomputable def UVNativeTupleHistory.lineBlackSlot (t : UVNativeTupleHistory P)
    (l : Fin t.2.1.val.toList.length) :
    Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords P))) :=
  firstTreeRoleBlackSlot (firstTreeChoiceRole (fun j =>
    (firstTreeInputSlotLabel (physicalTorusOuterWords P) j).2 != 0) t.1.val) t.1.property
    (jetKernelOneStepHistoryBlackEmbedding t.2.2.val l)

/-- The white slot of the selected line `l` of a native tuple history. -/
@[expose] noncomputable def UVNativeTupleHistory.lineWhiteSlot (t : UVNativeTupleHistory P)
    (l : Fin t.2.1.val.toList.length) :
    Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords P))) :=
  firstTreeRoleWhiteSlot (firstTreeChoiceRole (fun j =>
    (firstTreeInputSlotLabel (physicalTorusOuterWords P) j).2 != 0) t.1.val) t.1.property
    (jetKernelOneStepHistoryWhiteEmbedding t.2.2.val l)

variable (P) in
/-- The coloured quotient site of a slot of the input words. -/
@[expose] noncomputable def uvNativeSlotSite
    (s : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords P)))) :
    QuotientHexVertex (rgPeriodLattice T.basis) :=
  (rgBerezinCoordinateIndex T (firstTreeInputSlotLabel (physicalTorusOuterWords P) s).1,
    decide ((firstTreeInputSlotLabel (physicalTorusOuterWords P) s).2 = 0))

/-- The site of a slot lies in the support of the primitive that owns the slot. -/
theorem uvNativeSlotSite_mem
    (s : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords P)))) :
    uvNativeSlotSite P s ∈ torusFirstTreesInputSupport
      (P ((firstTreeInputWordFamily (physicalTorusOuterWords P)).owner s)) :=
  (vacuumTorus_nativeSlot_injective_and_mem P).2 s

/-- The owner distances of the two endpoint sites of a selected line differ by at most the length
of the line. -/
theorem UVNativeTupleHistory.lineSite_ownerDist_le (root : HexCoord) (t : UVNativeTupleHistory P)
    (l : Fin t.2.1.val.toList.length) :
    uvSectionOwnerDist T root (uvNativeSlotSite P (t.lineBlackSlot l)).1 ≤
      uvSectionOwnerDist T root (uvNativeSlotSite P (t.lineWhiteSlot l)).1 +
        momentumNorm (((t.selectedDisplacement l).1, (t.selectedDisplacement l).2)) ∧
    uvSectionOwnerDist T root (uvNativeSlotSite P (t.lineWhiteSlot l)).1 ≤
      uvSectionOwnerDist T root (uvNativeSlotSite P (t.lineBlackSlot l)).1 +
        momentumNorm (((t.selectedDisplacement l).1, (t.selectedDisplacement l).2)) :=
  uvSectionOwnerDist_le_shortestLine T root _ _

/-- The owners of the black and white slot of the selected line `l` are the endpoints of the
`l`-th edge of the spanning tree. -/
theorem UVNativeTupleHistory.line_owners_eq (t : UVNativeTupleHistory P)
    (l : Fin t.2.1.val.toList.length) :
    s((firstTreeInputWordFamily (physicalTorusOuterWords P)).owner (t.lineBlackSlot l),
      (firstTreeInputWordFamily (physicalTorusOuterWords P)).owner (t.lineWhiteSlot l)) =
    s((t.2.1.val.toList.get l).1.1, (t.2.1.val.toList.get l).1.2) := by
  let word := physicalTorusOuterWords P
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) t.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role t.1.property)
  have hc := (Finset.mem_filter.mp t.2.2.property).2
  have H := (jetKernelOneStep_history_compatible_slots t.2.1.val.toList f.blackVertex f.whiteVertex
    t.2.2.val).mp hc
  have hl : (l : ℕ) < (List.zipWith (fun i j => s(f.blackVertex i, f.whiteVertex j))
      (contractionHistoryBlack t.2.2.val) (contractionHistoryWhite t.2.2.val)).length := by
    simp only [List.length_zipWith, contractionHistoryBlack_length, contractionHistoryWhite_length,
      min_self]
    exact l.2
  have := List.getElem_of_eq H hl
  simp only [List.getElem_zipWith, List.getElem_map] at this
  exact this

/-- The path bound for a native tuple history: the owner distance from the root of any support
vertex of any primitive is at most that of a given support vertex of a given primitive, plus the
registered internal lengths of all primitives, plus the total selected length. -/
theorem UVNativeTupleHistory.ownerDist_le_of_mem_support {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (hT : T ∈ D.tori) (root : HexCoord) (t : UVNativeTupleHistory P)
    (hs : ∀ i, (uvNativeUnaryPrimitiveLength D hT (P i)).isSome)
    {u₀ : Fin (k+1)} {x₀ : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hx₀ : x₀ ∈ torusFirstTreesInputSupport (P u₀))
    {i : Fin (k+1)} {z : QuotientHexVertex (rgPeriodLattice T.basis)}
    (hz : z ∈ torusFirstTreesInputSupport (P i)) :
    uvSectionOwnerDist T root z.1 ≤ uvSectionOwnerDist T root x₀.1 +
      ∑ v, (uvNativeUnaryPrimitiveLength D hT (P v)).getD 0 + t.selectedLength := by
  let S := t.2.1.val
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (k+1)) => e.1.1) (fun e => e.1.2) S
  have hreach : G.Reachable u₀ i := by
    have hc := (Finset.mem_filter.mp t.2.1.property).2
    have h : G.reachableSetoid u₀ i := by rw [hc]; trivial
    exact h
  let g (l : Fin S.toList.length) : ℝ :=
    momentumNorm ((t.selectedDisplacement l).1, (t.selectedDisplacement l).2)
  let edge (l : Fin S.toList.length) : Sym2 (Fin (k+1)) :=
    s((S.toList.get l).1.1, (S.toList.get l).1.2)
  let w (ε : Sym2 (Fin (k+1))) : ℝ := ∑ l, if edge l = ε then g l else 0
  have hg : ∀ l, 0 ≤ g l := fun l => momentumNorm_nonneg _
  have hW : ∀ F : Finset (Sym2 (Fin (k+1))), ∑ ε ∈ F, w ε ≤ t.selectedLength := by
    intro F
    simp only [w]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq]
    exact Finset.sum_le_sum fun l _ => by
      split_ifs <;> first | exact le_rfl | exact hg l
  have hprim : ∀ v, ∀ y ∈ (torusFirstTreesInputSupport (P v) :
        Set (QuotientHexVertex (rgPeriodLattice T.basis))),
      ∀ y' ∈ (torusFirstTreesInputSupport (P v) :
        Set (QuotientHexVertex (rgPeriodLattice T.basis))),
      uvSectionOwnerDist T root y'.1 ≤ uvSectionOwnerDist T root y.1 +
        (uvNativeUnaryPrimitiveLength D hT (P v)).getD 0 := fun v y hy y' hy' =>
    uvSectionOwnerDist_le_of_mem_inputSupport D hT root (P v) (hs v) hy hy'
  have hstep : ∀ u u', G.Adj u u' →
      ∃ x ∈ (torusFirstTreesInputSupport (P u) :
        Set (QuotientHexVertex (rgPeriodLattice T.basis))),
      ∃ x' ∈ (torusFirstTreesInputSupport (P u') :
        Set (QuotientHexVertex (rgPeriodLattice T.basis))),
      uvSectionOwnerDist T root x'.1 ≤ uvSectionOwnerDist T root x.1 + w s(u, u') := by
    intro u u' hadj
    have hmem : s(u, u') ∈ G.edgeSet := hadj
    have hes := forestHistoryGraph_edgeSet (V := Fin (k+1)) (⊥ : SimpleGraph (Fin (k+1))) S.toList
    have hmem' : s(u, u') ∈ (forestHistoryGraph (fun e : ForestPair (Fin (k+1)) => e.1.1)
      (fun e => e.1.2) ⊥ S.toList).edgeSet := hmem
    rw [hes] at hmem'
    simp only [SimpleGraph.edgeSet_bot, Set.empty_union, Set.mem_ofPred_eq] at hmem'
    obtain ⟨e, he, hue⟩ := hmem'
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp he
    have hedge : edge l = s(u, u') := hue.symm
    have hwl : g l ≤ w s(u, u') := by
      have := Finset.single_le_sum
        (f := fun l' => if edge l' = s(u, u') then g l' else 0)
        (fun l' _ => by split_ifs <;> simp [hg l']) (Finset.mem_univ l)
      simpa [hedge] using this
    have hcompat := (t.line_owners_eq l).trans hedge
    have hline := t.lineSite_ownerDist_le root l
    rcases Sym2.eq_iff.mp hcompat with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨uvNativeSlotSite P (t.lineBlackSlot l), ?_, uvNativeSlotSite P (t.lineWhiteSlot l),
        ?_, ?_⟩
      · have := uvNativeSlotSite_mem (t.lineBlackSlot l)
        rw [h1] at this
        exact this
      · have := uvNativeSlotSite_mem (t.lineWhiteSlot l)
        rw [h2] at this
        exact this
      · have := hline.2
        linarith
    · refine ⟨uvNativeSlotSite P (t.lineWhiteSlot l), ?_, uvNativeSlotSite P (t.lineBlackSlot l),
        ?_, ?_⟩
      · have := uvNativeSlotSite_mem (t.lineWhiteSlot l)
        rw [h2] at this
        exact this
      · have := uvNativeSlotSite_mem (t.lineBlackSlot l)
        rw [h1] at this
        exact this
      · have := hline.1
        linarith
  exact path_cost_bound G (fun v => (torusFirstTreesInputSupport (P v) :
      Set (QuotientHexVertex (rgPeriodLattice T.basis))))
    (fun z => uvSectionOwnerDist T root z.1)
    (fun v => (uvNativeUnaryPrimitiveLength D hT (P v)).getD 0) w
    (fun v => uvNativeUnaryPrimitiveLength_getD_nonneg D hT _) t.selectedLength hW hprim hstep
    hreach x₀ hx₀ z hz

/-- A uniform bound on the owner distances of all slot sites bounds those of the endpoint sites of
every selected line. -/
theorem UVNativeTupleHistory.lineSite_ownerDist_le_of_slots (root : HexCoord)
    (t : UVNativeTupleHistory P) {B : ℝ}
    (hB : ∀ s : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords P))),
      uvSectionOwnerDist T root (uvNativeSlotSite P s).1 ≤ B)
    (l : Fin t.2.1.val.toList.length) :
    uvSectionOwnerDist T root (uvNativeSlotSite P (t.lineBlackSlot l)).1 ≤ B ∧
    uvSectionOwnerDist T root (uvNativeSlotSite P (t.lineWhiteSlot l)).1 ≤ B :=
  ⟨hB _, hB _⟩

end Tuple

end TiltedIsing.Impl.RG.Packet3
