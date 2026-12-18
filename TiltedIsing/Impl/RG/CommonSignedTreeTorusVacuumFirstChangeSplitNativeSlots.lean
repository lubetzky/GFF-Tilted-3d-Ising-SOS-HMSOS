-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangePatchSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRooted
import Mathlib.Tactic

/-! # Fast-slot support before any torus lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped ENNReal Classical

private theorem torusVacuum_edgeWord_mem_support
    {T : RGTorusShape} (e : RGTorusEdgeOrbit T)
    (z : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2)
    (hz : z ∈ torusFirstTreesPatternEdgeWord e) :
    (rgBerezinCoordinateIndex T z.1, decide (z.2 = 0)) ∈ rgTorusEdgeOrbitSupport e := by
  have hwhite : (rgBerezinWhiteEndpoint e).2 = false := by
    simp [rgBerezinWhiteEndpoint, rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]
  have hblack : (rgBerezinBlackEndpoint e).2 = true := e.1.2
  simp only [torusFirstTreesPatternEdgeWord, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · rw [Equiv.apply_symm_apply]
    exact Finset.mem_insert.mpr (Or.inl (Prod.ext rfl hblack.symm))
  · rw [Equiv.apply_symm_apply]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext rfl hwhite.symm)))

/-- Each original vacuum endpoint is an ordered partial-matching word.
Its labelled slots are distinct on the quotient, including for the large
endpoints used by the exceptional torus rows. -/
theorem vacuumTorus_patternWord_nodup {T : RGTorusShape} (P : RGTorusPattern T) :
    (torusFirstTreesPatternWord P).Nodup := by
  unfold torusFirstTreesPatternWord
  apply List.nodup_flatMap.mpr
  constructor
  · intro e _
    simp [torusFirstTreesPatternEdgeWord]
  · apply P.1.nodup_toList.imp_of_mem
    intro e f he hf hne
    change List.Disjoint (torusFirstTreesPatternEdgeWord e) (torusFirstTreesPatternEdgeWord f)
    intro z hz hz'
    have hd := P.2.2.1 e (Finset.mem_toList.mp he) f (Finset.mem_toList.mp hf) hne
    exact Finset.disjoint_left.mp hd (torusVacuum_edgeWord_mem_support e z hz)
      (torusVacuum_edgeWord_mem_support f z hz')

/-- The owner and physical colour-position label identify any actual
native occurrence. The proof uses only the partial matching on the
quotient and thus applies also without a regular planar lift. -/
theorem vacuumTorus_nativeSlot_injective_and_mem
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) :
    let word := physicalTorusOuterWords q
    let a := firstTreeInputWordFamily word
    let label := firstTreeInputSlotLabel word
    let x t : QuotientHexVertex (rgPeriodLattice T.basis) :=
      (rgBerezinCoordinateIndex T (label t).1, decide ((label t).2 = 0))
    Function.Injective (fun t => (a.owner t,x t)) ∧
      ∀ t, x t ∈ torusFirstTreesInputSupport (q (a.owner t)) := by
  intro word a label x
  constructor
  · intro t u he
    have ho : a.owner t = a.owner u := congrArg Prod.fst he
    have hcoord : (label t).1 = (label u).1 :=
      (rgBerezinCoordinateIndex T).injective (congrArg (fun z => z.2.1) he)
    have hcolour : (label t).2 = (label u).2 := by
      have h : decide ((label t).2 = 0) = decide ((label u).2 = 0) :=
        congrArg (fun z => z.2.2) he
      rcases Fin.eq_zero_or_eq_succ (label t).2 with ht | ⟨t',ht⟩ <;>
        rcases Fin.eq_zero_or_eq_succ (label u).2 with hu | ⟨u',hu⟩
      · rw [ht,hu]
      · simp [ht,hu] at h
      · simp [ht,hu] at h
      · rw [ht,hu,Subsingleton.elim t' u']
    exact firstTreeInputWordFamily_position_injective word
      (fun v => vacuumTorus_patternWord_nodup (torusFirstTreesInputPattern (q v)))
      (Prod.ext ho (Prod.ext hcoord hcolour))
  · intro t
    let v := a.owner t
    let P := torusFirstTreesInputPattern (q v)
    have ht : label t ∈ torusFirstTreesPatternWord P := List.get_mem _ _
    obtain ⟨e,he,hz⟩ := List.mem_flatMap.mp ht
    change x t ∈ torusFirstTreesInputSupport (q v)
    rw [← torusFirstTrees_inputPattern_support]
    exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_toList.mp he,torusVacuum_edgeWord_mem_support e (label t) hz⟩

/-- Every vertex in an input's physical footprint occurs at a slot of
the same original word. The assignment retains the owner and colour. -/
theorem vacuumTorus_nativeSlot_exists_of_mem_support
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (v : Fin k)
    (z : QuotientHexVertex (rgPeriodLattice T.basis))
    (hz : z ∈ torusFirstTreesInputSupport (q v)) :
    let word := physicalTorusOuterWords q
    let a := firstTreeInputWordFamily word
    let label := firstTreeInputSlotLabel word
    ∃ t, a.owner t = v ∧ (rgBerezinCoordinateIndex T (label t).1, decide ((label t).2 = 0)) = z := by
  intro word a label
  rw [← torusFirstTrees_inputPattern_support] at hz
  obtain ⟨e,he,hz⟩ := Finset.mem_biUnion.mp hz
  have hwhite : (rgBerezinWhiteEndpoint e).2 = false := by
    simp [rgBerezinWhiteEndpoint, rgTorusEdgeWhiteEndpoint, quotientNeighbor, e.1.2]
  have hblack : (rgBerezinBlackEndpoint e).2 = true := e.1.2
  have hp : ∃ l ∈ word v, (rgBerezinCoordinateIndex T l.1, decide (l.2 = 0)) = z := by
    rcases Finset.mem_insert.mp hz with rfl | h
    · let l := ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1,(0 : Fin 2))
      refine ⟨l,List.mem_flatMap.mpr ⟨e,Finset.mem_toList.mpr he,by simp [l,torusFirstTreesPatternEdgeWord]⟩,?_⟩
      exact Prod.ext (Equiv.apply_symm_apply _ _) hblack.symm
    · obtain rfl := Finset.mem_singleton.mp h
      let l := ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1,(1 : Fin 2))
      refine ⟨l,List.mem_flatMap.mpr ⟨e,Finset.mem_toList.mpr he,by simp [l,torusFirstTreesPatternEdgeWord]⟩,?_⟩
      exact Prod.ext (Equiv.apply_symm_apply _ _) hwhite.symm
  obtain ⟨l,hl,hlabel⟩ := hp
  obtain ⟨t,ht⟩ := List.get_of_mem hl
  refine ⟨(firstTreeInputSlotEnum word).symm ⟨v,t⟩,?_,?_⟩
  · change ((firstTreeInputSlotEnum word) ((firstTreeInputSlotEnum word).symm ⟨v,t⟩)).1 = _
    rw [Equiv.apply_symm_apply]
  · have h : label ((firstTreeInputSlotEnum word).symm ⟨v,t⟩) = l := by
      unfold label firstTreeInputSlotLabel
      rw [Equiv.apply_symm_apply]
      exact ht
    rwa [h]

/-- Bound the selected line sum by the native physical support edge
even at a torus endpoint with no regular lift. -/
theorem vacuumTorus_nativeOrientedEndpointWeight_le_support
    {T : RGTorusShape} {n : ℕ} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin (k+1) → TorusFirstTreesInput T J)
    (a : ℝ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ) :
    let word := physicalTorusOuterWords q
    let slots := firstTreeInputWordFamily word
    let label := firstTreeInputSlotLabel word
    ∀ (B W : Fin n ↪ Fin (Fintype.card (FirstTreeInputSlot word))) (u v : Fin (k+1)),
      let x t := rgBerezinCoordinateIndex T (label t).1
      let d i j := torusFirstStepModeCoordinates (x (B i)).out - torusFirstStepModeCoordinates (x (W j)).out
      let L : Matrix (Fin n) (Fin n) ℂ := fun i j =>
        (firstIntegrationSpatialWeight a
          (d i j + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d i j)).val) : ℂ) *
          C (label (B i)).1 (label (W j)).1
      firstTreeOrientedEndpointWeight (slots.owner ∘ B) (slots.owner ∘ W) L u v ≤
        firstTreeSupportEdge (vacuumTorusSelectedSupportLine T a C)
          (torusFirstTreesInputSupport (q u)) (torusFirstTreesInputSupport (q v)) := by
  intro word slots label B W u v x d L
  let Y t : QuotientHexVertex (rgPeriodLattice T.basis) := (x t, decide ((label t).2 = 0))
  obtain ⟨hinj,hmem⟩ := vacuumTorus_nativeSlot_injective_and_mem q
  apply firstTreeOrientedEndpointWeight_le (slots.owner ∘ B) (slots.owner ∘ W) L (Y ∘ B) (Y ∘ W)
    (fun u => torusFirstTreesInputSupport (q u)) (vacuumTorusSelectedSupportLine T a C)
    (hinj.comp B.injective) (hinj.comp W.injective) (fun i => hmem (B i)) (fun j => hmem (W j)) _ u v
  intro i j
  unfold vacuumTorusSelectedSupportLine
  apply ENNReal.ofReal_le_ofReal
  have h (p q : HexCoord ⧸ rgPeriodLattice T.basis) : 0 ≤ vacuumTorusSelectedLineMass T a C p q :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have he : ‖L i j‖ = vacuumTorusSelectedLineMass T a C (x (B i)) (x (W j)) := by
    unfold L vacuumTorusSelectedLineMass
    simp only [x, d, Equiv.symm_apply_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ firstIntegrationSpatialWeight a _ from Real.exp_nonneg _)]
  rw [he]
  exact le_add_of_nonneg_right (h _ _)

end TiltedIsing.Impl.RG.Packet3

