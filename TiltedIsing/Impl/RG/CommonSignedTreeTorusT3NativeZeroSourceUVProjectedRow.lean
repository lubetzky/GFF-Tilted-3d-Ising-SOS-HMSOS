-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVBalancedHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarCutoffRow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVProjectedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularCumulantMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import Mathlib.Tactic

/-! # The principal UV row in the native planar order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51 Matrix

private theorem vacuum_coordinate_eq_scaledBBF
    {V : Type*} [Fintype V] [LinearOrder V] {q t k : ℕ}
    (G : GaussianOccurrenceFamily V (q+q+t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (out : Fin t → Fin (2*0)) (ht : t = 0) (scale : ℂ) (amp : Fin k → ℂ) :
    (scale * ∏ v, amp v) * torusFirstStepBBFCoordinateSummand G C (fun _ => 0) ∅ S h out =
      outerBBFProduct S G.blackVertex G.whiteVertex h
        (scale * G.wickSign * (contractionHistorySign h : ℂ)) amp C := by
  unfold torusFirstStepBBFCoordinateSummand outerBBFProduct outerResidualIntegral
  rw [mul_assoc (_ * _ * _ * _), vacuumPlanar_exteriorFactor_eq_one _ out ht, mul_one]
  ring

/-- Every compatible vacuum history on an embedded quotient lift occurs
once in the original planar ordering, with the same signed coordinate,
spanning tree and ordered selected line positions. -/
theorem physicalT3_nativeUVProjectedHistoryEquiv_of_lift
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (h0 : VacuumTorusTupleHistory p) (line : HexCoord → ℂ) :
    let words := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel words
    let A := vacuumBarePlanarWords P
    let lab := firstTreeInputSlotLabel A
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      (∀ j, (x j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label j).1 ∧
        (x j, decide ((label j).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words j).1).support : Set HexVertex)) →
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun a b =>
      line (torusFirstStepModeCoordinates (x a) - torusFirstStepModeCoordinates (x b))
    let L : Matrix (Fin (Fintype.card (FirstTreeInputSlot A))) _ ℂ := fun a b =>
      line (torusFirstStepModeCoordinates (lab a).1 - torusFirstStepModeCoordinates (lab b).1)
    ∃ e : VacuumTorusTupleHistory p ≃ VacuumBarePlanarHistory P, ∀ h,
      (e h).2.1 = h.2.1 ∧
      (torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily words)
        (fun j => (label j).2 != 0) id id (fun _ => 0) ∅ h =
      torusFirstStepBBFCoordinateEntry L (firstTreeInputWordFamily A)
        (fun j => !(lab j).2) id id (fun _ => 0) ∅ (e h)) ∧
      (physicalT3NativeUVSelectedOccurrences (e h)).map (fun z => ((lab z.1).1, (lab z.2).1)) =
        (physicalT3NativeUVSelectedOccurrences h).map (fun z => (x z.1, x z.2)) := by
  classical
  intro words label A lab x hx C L
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h0.1.val
  let g := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum role h0.1.property)
  let bs := firstTreeRoleBlackSlot role h0.1.property
  let ws := firstTreeRoleWhiteSlot role h0.1.property
  obtain ⟨choice, hChoice, E, hE, B, W, hB, hW, hSign⟩ :=
    physicalT3_nativeUV_projectedWickOrder p P hi hproj h0
  let a := firstTreeInputWordFamily A
  let ca j := !(lab j).2
  let ra := firstTreeChoiceRole ca choice.val
  let G := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum ra choice.property)
  let ba := firstTreeRoleBlackSlot ra choice.property
  let wa := firstTreeRoleWhiteSlot ra choice.property
  have hPos j : x j = (lab (E j)).1 := by
    obtain ⟨_,hSite,hColour,hMem⟩ := hE j
    have hxj := hx j
    have hMem' : ((lab (E j)).1, decide ((label j).2 = 0)) ∈
        (P (firstTreeInputSlotEnum words j).1).support := by
      rw [← hColour]
      exact hMem
    have heq := hi (firstTreeInputSlotEnum words j).1 hxj.2 hMem'
      (Prod.ext (hxj.1.trans hSite.symm) rfl)
    exact congrArg Prod.fst heq
  have hb : g.blackVertex = G.blackVertex ∘ B := by
    funext j
    have ho := (hE (bs j)).1
    rw [hB j] at ho
    exact ho.symm
  have hw : g.whiteVertex = G.whiteVertex ∘ W := by
    funext j
    have ho := (hE (ws j)).1
    rw [hW j] at ho
    exact ho.symm
  have hc : C.submatrix bs ws = (L.submatrix ba wa).submatrix B W := by
    funext a b
    change line (torusFirstStepModeCoordinates (x (bs a)) -
      torusFirstStepModeCoordinates (x (ws b))) =
      line (torusFirstStepModeCoordinates (lab (ba (B a))).1 -
        torusFirstStepModeCoordinates (lab (wa (W b))).1)
    rw [hPos (bs a), hPos (ws b), hB a, hW b]
  obtain ⟨e, he⟩ := physicalT3_nativeUVBalancedHistoriesEquiv_of_colourBlocks
    (firstTreeInputWordFamily words) a (fun j => (label j).2 != 0) ca C L h0.1 choice
    (vacuumPlanar_bbfVacuumChoice_eq_univ h0) hChoice E B W hB hW hb hw hc hSign
  refine ⟨e, fun h => ⟨(he h).1, (he h).2.1, ?_⟩⟩
  rw [(he h).2.2, List.map_map]
  apply List.map_congr_left
  intro z _
  exact (Prod.ext (hPos z.1) (hPos z.2)).symm

/-- The signed principal rows and the selected line positions use a
single bijection on the complete balanced history fibre. -/
theorem physicalT3_nativeUVProjectedRows_eq_planar
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weight : LiquidHoneycombWeights) (line : HexCoord → ℂ)
    {T : RGTorusShape} {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (h₀ : VacuumTorusTupleHistory p) :
    let words := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel words
    let lab := firstTreeInputSlotLabel (vacuumBarePlanarWords P)
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      (∀ j, (x j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label j).1 ∧
        (x j, decide ((label j).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words j).1).support : Set HexVertex)) →
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ weight (P v) []
    ∃ e : VacuumTorusTupleHistory p ≃ VacuumBarePlanarHistory P, ∀ h,
      let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
      let g := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
        (firstTreeBalancedRoleEnum role h.1.property)
      let bs := firstTreeRoleBlackSlot role h.1.property
      let ws := firstTreeRoleWhiteSlot role h.1.property
      let C a b := line (torusFirstStepModeCoordinates (x (bs a)) -
        torusFirstStepModeCoordinates (x (ws b)))
      (e h).2.1 = h.2.1 ∧
      (outerBBFProduct h.2.1.val g.blackVertex g.whiteVertex h.2.2.1.val
        (physicalVacuumOrderSign 0 ⟨p, h⟩) amp C =
        physicalT3NativeUVPlanarRow D β ξ weight line P (e h)) ∧
      (physicalT3NativeUVSelectedOccurrences (e h)).map (fun z => ((lab z.1).1, (lab z.2).1)) =
        (physicalT3NativeUVSelectedOccurrences h).map (fun z => (x z.1, x z.2)) := by
  intro words label lab x hx amp
  obtain ⟨e, he⟩ := physicalT3_nativeUVProjectedHistoryEquiv_of_lift p P hi hproj h₀ line x hx
  refine ⟨e, ?_⟩
  intro h role g bs ws C
  refine ⟨(he h).1, ?_, (he h).2.2⟩
  let fact : ℂ := ((k+1).factorial : ℂ)⁻¹
  have ht := vacuumPlanar_fullChoice_externalCount (fun j => (label j).2 != 0) h.1.val
    (vacuumPlanar_bbfVacuumChoice_eq_univ h)
  let noExternal : IsEmpty (Fin (firstTreeRoleCount role .external)) :=
    ⟨fun j => Fin.elim0 (Fin.cast ht j)⟩
  have hVac : ∀ {d : ℕ} [IsEmpty (Fin d)] (v : Fin d → GeneratorSpace 0),
      (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ d v) = 1 := by
    intro d _ v
    have hd₀ : d = 0 := Nat.eq_zero_of_not_pos fun h => isEmptyElim (⟨0,h⟩ : Fin d)
    subst d
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← monomialBasis_empty 0]
    simp
  have htor :
      physicalVacuumOrderSign 0 ⟨p,h⟩ = fact * g.wickSign * (contractionHistorySign h.2.2.1.val : ℂ) := by
    simp only [physicalVacuumOrderSign, g, role, words, label, fact, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_mul, Finset.prod_of_isEmpty, mul_one, hVac]
  let C₀ : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun a b =>
    line (torusFirstStepModeCoordinates (x a) - torusFirstStepModeCoordinates (x b))
  let read := torusFirstStepBBFCoordinateEntry C₀ (firstTreeInputWordFamily words)
    (fun j => (label j).2 != 0) id id (fun _ => 0) ∅ h
  have hBBF : (fact * ∏ v, amp v) * read =
      outerBBFProduct h.2.1.val g.blackVertex g.whiteVertex h.2.2.1.val
        (fact * g.wickSign * (contractionHistorySign h.2.2.1.val : ℂ)) amp C :=
    vacuum_coordinate_eq_scaledBBF g C h.2.1.val h.2.2.1.val h.2.2.2 ht fact amp
  rw [htor, ← hBBF]
  exact congrArg ((fact * ∏ v, amp v) * ·) (he h).2.1

/-- A source-free principal row on an embedded planar lift is exactly
an original signed planar row. The global Wick sign cancels the signs of
the two colour permutations of the ordered history and its cofactor. -/
theorem physicalT3_nativeUVProjectedRow_eq_planar
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weight : LiquidHoneycombWeights) (line : HexCoord → ℂ)
    {T : RGTorusShape} {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (h : VacuumTorusTupleHistory p) :
    let words := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.1.val
    let g := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role h.1.property)
    let bs := firstTreeRoleBlackSlot role h.1.property
    let ws := firstTreeRoleWhiteSlot role h.1.property
    ∀ x : Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord,
      (∀ j, (x j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label j).1 ∧
        (x j, decide ((label j).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words j).1).support : Set HexVertex)) →
    let C a b := line (torusFirstStepModeCoordinates (x (bs a)) -
      torusFirstStepModeCoordinates (x (ws b)))
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ weight (P v) []
    ∃ H : VacuumBarePlanarHistory P, H.2.1 = h.2.1 ∧
      outerBBFProduct h.2.1.val g.blackVertex g.whiteVertex h.2.2.1.val
        (physicalVacuumOrderSign 0 ⟨p, h⟩) amp C =
      physicalT3NativeUVPlanarRow D β ξ weight line P H := by
  intro words label role g bs ws x hx C amp
  obtain ⟨e, he⟩ := physicalT3_nativeUVProjectedRows_eq_planar D β ξ weight line p P hi hproj h x hx
  exact ⟨e h, (he h).1, (he h).2.1⟩

end TiltedIsing.Impl.RG.Packet3
