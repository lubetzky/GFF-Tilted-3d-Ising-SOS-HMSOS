-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSlotGeometry
import Mathlib.Tactic

/-! # Quotient-ordered original words of regular planar inputs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The original paired planar word can be enumerated in the order
used by its quotient projection. The permutation moves whole pairs,
and the labels are exactly those of the projected BBF history. -/
theorem vacuumPlanar_exists_pairOrder_of_regularProjection
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v)) :
    ∃ pairs : Fin k → List (HexVertex × HexVertex), ∀ v,
      (pairs v).Perm (P v).edges.toList ∧
      let V := (pairs v).flatMap (fun e => [e.1,e.2])
      V.Perm (vacuumBarePlanarWords P v) ∧ V.Nodup ∧
      V.map (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)) =
        physicalTorusOuterWords q v := by
  classical
  choose pairs hperm hproj using fun v =>
    regularEndpoint_exists_orderedEdges T (q v) (P v) (hi v) (hp v)
  refine ⟨pairs,fun v => ⟨hperm v,?_⟩⟩
  let V := (pairs v).flatMap (fun e => [e.1,e.2])
  have hV : V.Perm (vacuumBarePlanarWords P v) :=
    (hperm v).flatMap (fun _ _ => List.Perm.refl _)
  refine ⟨hV,hV.nodup_iff.mpr (vacuumPlanar_bareWords_nodup P v),?_⟩
  let L := torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)
  change V.map L = _
  unfold V physicalTorusOuterWords torusFirstTreesPatternWord
  rw [← hproj v, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro e he
  have hs := (P v).edges_spec (Finset.mem_toList.mp ((hperm v).mem_iff.mp he))
  simpa only [List.map_cons, List.map_nil, L, Function.comp_def] using
    (torusFirstStep_planarEdgeOrbit_word T e hs.1 hs.2.1).symm

/-- Reordering a complete word by pairs gives an equivalence of its
original occurrences that preserves the owner and absolute site. -/
theorem vacuumPlanar_wordOccurrences_equiv_of_perm {k : ℕ}
    (A B : Fin k → List HexVertex) (hp : ∀ v, (A v).Perm (B v)) (hA : ∀ v, (A v).Nodup) :
    ∃ E : Fin (Fintype.card (FirstTreeInputSlot A)) ≃ Fin (Fintype.card (FirstTreeInputSlot B)),
      ∀ j, (firstTreeInputWordFamily B).owner (E j) = (firstTreeInputWordFamily A).owner j ∧
        firstTreeInputSlotLabel B (E j) = firstTreeInputSlotLabel A j := by
  classical
  let f (j : Fin (Fintype.card (FirstTreeInputSlot A))) :=
    ((firstTreeInputWordFamily A).owner j, firstTreeInputSlotLabel A j)
  let g (j : Fin (Fintype.card (FirstTreeInputSlot B))) :=
    ((firstTreeInputWordFamily B).owner j, firstTreeInputSlotLabel B j)
  have hf : Function.Injective f := firstTreeInputWordFamily_position_injective A hA
  have hg : Function.Injective g := firstTreeInputWordFamily_position_injective B
    (fun v => (hp v).nodup_iff.mp (hA v))
  have hmem (C : Fin k → List HexVertex) (v : Fin k) (x : HexVertex) :
      (v,x) ∈ Set.range (fun j => ((firstTreeInputWordFamily C).owner j,
        firstTreeInputSlotLabel C j)) ↔ x ∈ C v := by
    constructor
    · rintro ⟨j,hj⟩
      have ho : (firstTreeInputSlotEnum C j).1 = v := congrArg Prod.fst hj
      have hl : (C (firstTreeInputSlotEnum C j).1).get (firstTreeInputSlotEnum C j).2 = x :=
        congrArg Prod.snd hj
      rw [← ho, ← hl]
      exact List.get_mem _ _
    · intro hx
      obtain ⟨n,hn⟩ := List.get_of_mem hx
      refine ⟨(firstTreeInputSlotEnum C).symm ⟨v,n⟩,Prod.ext ?_ ?_⟩
      · exact congrArg Sigma.fst ((firstTreeInputSlotEnum C).apply_symm_apply ⟨v,n⟩)
      · change firstTreeInputSlotLabel C ((firstTreeInputSlotEnum C).symm ⟨v,n⟩) = x
        unfold firstTreeInputSlotLabel
        rw [Equiv.apply_symm_apply]
        exact hn
  have hr : Set.range f = Set.range g := by
    ext z
    rcases z with ⟨v,x⟩
    exact (hmem A v x).trans ((hp v).mem_iff.trans (hmem B v x).symm)
  let E := (Equiv.ofInjective f hf).trans ((Set.equivOfEq hr).trans (Equiv.ofInjective g hg).symm)
  refine ⟨E,fun j => ?_⟩
  have h : g (E j) = f j := Equiv.apply_ofInjective_symm hg (Set.equivOfEq hr (Equiv.ofInjective f hf j))
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

/-- The quotient ordering and the original paired ordering identify the
actual same physical occurrences. In particular, the original slot
coordinates give the lift used by the regular cutoff-row evaluator. -/
theorem vacuumPlanar_regularProjection_occurrenceEquiv
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v)) :
    let A := vacuumBarePlanarWords P
    let Q := physicalTorusOuterWords q
    ∃ E : Fin (Fintype.card (FirstTreeInputSlot Q)) ≃ Fin (Fintype.card (FirstTreeInputSlot A)),
      ∀ j, (firstTreeInputWordFamily A).owner (E j) = (firstTreeInputWordFamily Q).owner j ∧
        (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis))
          (firstTreeInputSlotLabel A (E j)) = firstTreeInputSlotLabel Q j := by
  classical
  intro A Q
  obtain ⟨pairs,hpairs⟩ := vacuumPlanar_exists_pairOrder_of_regularProjection q P hi hp
  let V v := (pairs v).flatMap (fun e => [e.1,e.2])
  let L := torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)
  have hmap (v : Fin k) : (V v).map L = Q v := (hpairs v).2.2.2
  have hlen (v : Fin k) : (Q v).length = (V v).length := by rw [← hmap v, List.length_map]
  obtain ⟨e,he⟩ := vacuumPlanar_wordOccurrences_equiv_of_perm V A
    (fun v => (hpairs v).2.1) (fun v => (hpairs v).2.2.1)
  let E₀ := (firstTreeInputSlotEnum Q).trans
    ((Equiv.sigmaCongrRight (fun v => finCongr (hlen v))).trans (firstTreeInputSlotEnum V).symm)
  have he₀ (j : Fin (Fintype.card (FirstTreeInputSlot Q))) :
      firstTreeInputSlotEnum V (E₀ j) =
        ⟨(firstTreeInputSlotEnum Q j).1, Fin.cast (hlen (firstTreeInputSlotEnum Q j).1)
          (firstTreeInputSlotEnum Q j).2⟩ := by
    simp only [E₀,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  refine ⟨E₀.trans e,fun j => ⟨(he (E₀ j)).1.trans ?_,?_⟩⟩
  · exact congrArg Sigma.fst (he₀ j)
  · rw [Equiv.trans_apply, (he (E₀ j)).2]
    unfold firstTreeInputSlotLabel
    rw [he₀]
    let v := (firstTreeInputSlotEnum Q j).1
    let n := (firstTreeInputSlotEnum Q j).2
    change L ((V v).get (Fin.cast (hlen v) n)) = (Q v).get n
    have hh := (List.ext_get_iff.mp (hmap v)).2 n.val
      (by rw [List.length_map]; exact (Fin.cast (hlen v) n).isLt) n.isLt
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using hh

end TiltedIsing.Impl.RG.Packet3

