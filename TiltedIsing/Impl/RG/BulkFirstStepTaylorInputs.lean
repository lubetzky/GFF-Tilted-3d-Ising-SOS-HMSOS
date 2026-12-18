-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepTaylorEvaluation
public import TiltedIsing.Impl.RG.FirstSourcesBareInputs
public import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
import Mathlib.Tactic

/-! # Physical source Taylor coefficients on actual mixed input tuples

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Slots are the original edges of every thin/fat
interaction pattern and the original single edge of each free source.
The finite enumeration retains repeated occurrences across inputs.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers

/-- Physical source coordinate of either orientation of a honeycomb
edge. On a valid edge this is its black anchor and direction. -/
noncomputable def firstBulkPhysicalEdge (e : HexVertex × HexVertex) : FirstSourceEdge :=
  (tileBlackAnchor e,edgeOrientation e.1 e.2)

@[simp] theorem firstBulkPhysicalEdge_free (e : FirstSourceEdge) :
    firstBulkPhysicalEdge (blackVertex e.1,whiteVertex (honeycombNeighborCoord e.1 e.2)) = e := by
  rcases e with ⟨x,i⟩
  apply Prod.ext
  · simp [firstBulkPhysicalEdge,tileBlackAnchor,blackVertex]
  · exact edgeOrientation_blackNeighbor x i

/-- The source endpoints on a valid edge are exactly its two original
physical occurrences, also when that edge was stored in reverse order. -/
theorem firstBulkPhysicalEdge_occurrences {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) :
    firstBulkSourceEdgeOccurrences (firstBulkPhysicalEdge e) =
      {firstTreePlanarOccurrence e.1,firstTreePlanarOccurrence e.2} := by
  rcases firstNodeOrientEdge_endpoints he with h | h
  · have hh := congrArg (fun e : HexVertex × HexVertex =>
        ({firstTreePlanarOccurrence e.1,firstTreePlanarOccurrence e.2} : Finset _)) h
    exact hh.symm
  · have hh := congrArg (fun e : HexVertex × HexVertex =>
        ({firstTreePlanarOccurrence e.1,firstTreePlanarOccurrence e.2} : Finset _)) h
    simpa only [firstBulkSourceEdgeOccurrences,firstBulkPhysicalEdge,
      firstNodeOrientEdge,Finset.pair_comm] using hh.symm

/-- All physical edges occurring in a tuple, with their original input
owners. Different inputs retain separate slots even for equal edges. -/
abbrev FirstBulkSourceSlot {r : ℕ} (p : Fin r → FirstSourceCombinedInput) :=
  (v : Fin r) × {e // e ∈ rgPlanarPatternEdges (firstSourceCombinedPattern (p v))}

/-- An enumeration of every original source occurrence. -/
noncomputable def firstBulkSourceSlotEquiv {r : ℕ} (p : Fin r → FirstSourceCombinedInput) :
    Fin (Fintype.card (FirstBulkSourceSlot p)) ≃ FirstBulkSourceSlot p :=
  (Fintype.equivFin _).symm

/-- The physical edge label of an enumerated source slot. -/
noncomputable def firstBulkTupleEdge {r : ℕ} (p : Fin r → FirstSourceCombinedInput)
    (j : Fin (Fintype.card (FirstBulkSourceSlot p))) : FirstSourceEdge :=
  firstBulkPhysicalEdge (firstBulkSourceSlotEquiv p j).2.val

/-- Only slots of pure free-source inputs lose the constant coefficient. -/
noncomputable def firstBulkTuplePure {r : ℕ} (p : Fin r → FirstSourceCombinedInput)
    (j : Fin (Fintype.card (FirstBulkSourceSlot p))) : Bool :=
  firstSourceIsPure (p (firstBulkSourceSlotEquiv p j).1)

/-- The actual physical-edge Taylor coefficient of the tuple's source
factor, with the factorial convention of Theorem 5.13 [`thm:bulk-first-step`]. -/
noncomputable def firstBulkTupleTaylorCoefficient {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) (m : FirstBulkSourceMultiIndex) : ℝ :=
  firstBulkTaylorCoefficient (firstBulkTupleEdge p) (firstBulkTuplePure p) m

private theorem freePattern_edges (e : FirstSourceEdge) :
    rgPlanarPatternEdges (firstSourceFreePattern e) =
      {(blackVertex e.1,whiteVertex (honeycombNeighborCoord e.1 e.2))} := by
  ext f
  simp [rgPlanarPatternEdges,firstSourceFreePattern]

/-- A mixed input's original source factor is the product over its
physical source slots. The pure case has exactly one slot. -/
theorem firstBulkInputFactor_slots (p : FirstSourceCombinedInput) (A : FirstSourceEdge → ℂ) :
    (∏ e ∈ rgPlanarPatternEdges (firstSourceCombinedPattern p),
      if firstSourceIsPure p then Complex.exp (A (firstBulkPhysicalEdge e))-1
      else Complex.exp (A (firstBulkPhysicalEdge e))) =
    firstSourceInputFactor (A ∘ firstBulkPhysicalEdge) A p := by
  cases p with
  | inl p =>
      simp [firstSourceIsPure,firstSourceCombinedPattern,firstSourceInputFactor,
        Complex.exp_sum,Function.comp_def]
  | inr e =>
      simp [firstSourceCombinedPattern,freePattern_edges,firstSourceIsPure,firstSourceInputFactor]

set_option backward.isDefEq.respectTransparency false in
/-- Product of positive Taylor envelopes is exactly the majorant of
the original mixed tuple. -/
theorem firstBulkTupleMajorant_slots {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) (ρ : ℝ) :
    (∏ j, if firstBulkTuplePure p j then Real.exp ρ-1 else Real.exp ρ) =
      ∏ v, firstSourceInputMajorant ρ (p v) := by
  change (∏ j, (fun s : FirstBulkSourceSlot p =>
    if firstSourceIsPure (p s.1) then Real.exp ρ-1 else Real.exp ρ)
      (firstBulkSourceSlotEquiv p j)) = _
  rw [(firstBulkSourceSlotEquiv p).prod_comp (fun s : FirstBulkSourceSlot p =>
    if firstSourceIsPure (p s.1) then Real.exp ρ-1 else Real.exp ρ),Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro v hv
  dsimp only
  rw [Finset.prod_const (b := if firstSourceIsPure (p v) then Real.exp ρ-1 else Real.exp ρ),
    Finset.card_univ,Fintype.card_coe]
  cases h : p v with
  | inl q =>
      simp only [firstSourceCombinedPattern,firstSourceIsPure,Bool.false_eq_true,ite_false,
        Finset.prod_const,Finset.card_univ,Fintype.card_coe,rgPlanarPatternEdges_card,
        firstSourceInputMajorant,firstSourceInputSize]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
  | inr e =>
      simp [firstSourceCombinedPattern,freePattern_edges,firstSourceIsPure,
        firstSourceInputMajorant]

set_option backward.isDefEq.respectTransparency false in
/-- The tuple coefficients evaluate to the actual physical source
factors of all interaction and free vertices, not only their envelope. -/
theorem firstBulkTupleTaylorCoefficient_evaluate_hasSum {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) (A : FirstSourceEdge → ℂ) :
    HasSum (fun m => (firstBulkTupleTaylorCoefficient p m : ℂ)*firstBulkSourceMonomial A m)
      (∏ v, firstSourceInputFactor (A ∘ firstBulkPhysicalEdge) A (p v)) := by
  have h := firstBulkTaylorCoefficient_evaluate_hasSum (firstBulkTupleEdge p) (firstBulkTuplePure p) A
  convert h using 1
  · rfl
  · symm
    change (∏ j, (fun s : FirstBulkSourceSlot p => if firstSourceIsPure (p s.1) then
      Complex.exp (A (firstBulkPhysicalEdge s.2.val))-1
      else Complex.exp (A (firstBulkPhysicalEdge s.2.val))) (firstBulkSourceSlotEquiv p j)) = _
    rw [(firstBulkSourceSlotEquiv p).prod_comp (fun s : FirstBulkSourceSlot p =>
      if firstSourceIsPure (p s.1) then Complex.exp (A (firstBulkPhysicalEdge s.2.val))-1
      else Complex.exp (A (firstBulkPhysicalEdge s.2.val))),Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro v hv
    change (∏ e : {e // e ∈ rgPlanarPatternEdges (firstSourceCombinedPattern (p v))},
      if firstSourceIsPure (p v) then Complex.exp (A (firstBulkPhysicalEdge e.val))-1
      else Complex.exp (A (firstBulkPhysicalEdge e.val))) = _
    rw [Finset.prod_coe_sort (rgPlanarPatternEdges (firstSourceCombinedPattern (p v)))
      (fun e => if firstSourceIsPure (p v) then Complex.exp (A (firstBulkPhysicalEdge e))-1
        else Complex.exp (A (firstBulkPhysicalEdge e)))]
    exact firstBulkInputFactor_slots (p v) A

/-- Exact absolute Taylor envelope of the actual mixed tuple. -/
theorem firstBulkTupleTaylorCoefficient_hasSum {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    HasSum (fun m => firstBulkTupleTaylorCoefficient p m * ρ^firstBulkSourceDegree m)
      (∏ v, firstSourceInputMajorant ρ (p v)) := by
  simpa only [firstBulkTupleTaylorCoefficient,firstBulkTupleMajorant_slots] using
    firstBulkTaylorCoefficient_hasSum (firstBulkTupleEdge p) (firstBulkTuplePure p) ρ hρ

/-- Every positively marked source endpoint lies in an original input
support, before any external legs or contraction edges are added. -/
theorem firstBulkTupleTaylorCoefficient_marks {r : ℕ}
    (p : Fin r → FirstSourceCombinedInput) (m : FirstBulkSourceMultiIndex)
    (hm : firstBulkTupleTaylorCoefficient p m ≠ 0) :
    m.support.biUnion firstBulkSourceEdgeOccurrences ⊆
      Finset.univ.biUnion (fun v =>
        (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (p v))).image firstTreePlanarOccurrence) := by
  intro x hx
  obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp
    (firstBulkTaylorCoefficient_support (firstBulkTupleEdge p) (firstBulkTuplePure p) m hm he)
  let s := firstBulkSourceSlotEquiv p j
  have hs := s.2.property
  have ha := (firstSourceCombinedPattern (p s.1)).1.2.1 s.2.val
    ((firstSourceCombinedPattern (p s.1)).2.1.mem_toFinset.mp hs)
  change x ∈ firstBulkSourceEdgeOccurrences (firstBulkPhysicalEdge s.2.val) at hx
  rw [firstBulkPhysicalEdge_occurrences ha] at hx
  apply Finset.mem_biUnion.mpr
  refine ⟨s.1,Finset.mem_univ _,?_⟩
  rcases Finset.mem_insert.mp hx with hx | hx
  · exact Finset.mem_image.mpr ⟨s.2.val.1,Finset.mem_biUnion.mpr ⟨s.2.val,hs,by simp⟩,hx.symm⟩
  · exact Finset.mem_image.mpr ⟨s.2.val.2,Finset.mem_biUnion.mpr ⟨s.2.val,hs,by simp⟩,
      (Finset.mem_singleton.mp hx).symm⟩

end TiltedIsing.Impl.RG
