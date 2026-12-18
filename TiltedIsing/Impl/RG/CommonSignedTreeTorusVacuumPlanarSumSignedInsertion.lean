-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWords
import Mathlib.Tactic

/-! # Signed complete insertions on regular projection fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Once the actual sites have been lifted into each embedded endpoint,
permuting its whole pairs preserves the signed complete insertion. This
works with arbitrary generators on the original occurrences. -/
theorem vacuumPlanar_regularProjection_insertion_eq
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin k → TorusFirstTreesInput T J) (P : Fin k → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (q v).map id Subtype.val = (P v).project T (hi v))
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (g : Fin k → HexVertex → Y)
    (x : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords q))) → HexVertex)
    (hx : ∀ l, let Q := physicalTorusOuterWords q
      x l ∈ (P (firstTreeInputSlotEnum Q l).1).support ∧
        (torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)) (x l) =
          firstTreeInputSlotLabel Q l) (v : Fin k) :
    (firstTreeInputWordFamily (physicalTorusOuterWords q)).insertion
        (fun l => g (firstTreeInputSlotEnum (physicalTorusOuterWords q) l).1 (x l)) v =
      (firstTreeInputWordFamily (vacuumBarePlanarWords P)).insertion
        (g v ∘ firstTreeInputSlotLabel (vacuumBarePlanarWords P)) v := by
  classical
  obtain ⟨pairs,hpairs⟩ := vacuumPlanar_exists_pairOrder_of_regularProjection q P hi hp
  let Q := physicalTorusOuterWords q
  let L := torusFirstStepImageTorusLabel T ∘ quotientHex (rgPeriodLattice T.basis)
  let W := (pairs v).flatMap (fun e => [e.1,e.2])
  have hmap : W.map L = Q v := (hpairs v).2.2.2
  have hn : (Q v).length = W.length := by rw [← hmap,List.length_map]
  let slot (i : Fin (Q v).length) := (firstTreeInputSlotEnum Q).symm ⟨v,i⟩
  have hslot (i : Fin (Q v).length) : firstTreeInputSlotEnum Q (slot i) = ⟨v,i⟩ :=
    (firstTreeInputSlotEnum Q).apply_symm_apply _
  have hpos (i : Fin (Q v).length) : x (slot i) = W.get (Fin.cast hn i) := by
    obtain ⟨hm,he⟩ := hx (slot i)
    change x (slot i) ∈ (P (firstTreeInputSlotEnum Q (slot i)).1).support at hm
    rw [hslot i] at hm
    change L (x (slot i)) = firstTreeInputSlotLabel Q (slot i) at he
    unfold firstTreeInputSlotLabel at he
    rw [hslot i] at he
    have hmapGet := (List.ext_get_iff.mp hmap).2 i.val
      (by rw [List.length_map]; exact (Fin.cast hn i).isLt) i.isLt
    have hquot : L (x (slot i)) = L (W.get (Fin.cast hn i)) := by
      rw [he]
      simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast] using hmapGet.symm
    have hmem : W.get (Fin.cast hn i) ∈ (P v).support :=
      (vacuumPlanar_bareWords_mem_iff_support P _ _).mp
        ((hpairs v).2.1.mem_iff.mp (List.get_mem _ _))
    apply hi v hm hmem
    have hcolour : Function.Injective (fun b : Bool => if b then (0 : Fin 2) else 1) := by
      intro b c
      cases b <;> cases c <;> simp
    exact Prod.ext ((rgBerezinCoordinateIndex T).symm.injective (congrArg Prod.fst hquot))
      (hcolour (congrArg Prod.snd hquot))
  rw [firstTreeInputWordFamily_insertion]
  let inj (z : HexVertex) := ExteriorAlgebra.ι ℂ (g v z)
  have hw : (List.ofFn fun i => x (slot i)) = W := by
    apply List.ext_get_iff.mpr
    refine ⟨by simpa only [List.length_ofFn] using hn,?_⟩
    intro i h₁ h₂
    rw [List.get_eq_getElem,List.getElem_ofFn]
    exact hpos ⟨i,by simpa only [List.length_ofFn] using h₁⟩
  have hleft : (firstTreeInputWordFamily Q).insertion
      (fun l => g (firstTreeInputSlotEnum Q l).1 (x l)) v = (W.map inj).prod := by
    rw [← hw]
    simp only [GaussianOccurrenceFamily.insertion,firstTreeInputWordFamily,
      firstTreeInputSlotWord,List.map_ofFn,Function.comp_def,inj]
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    change ExteriorAlgebra.ι ℂ (g (firstTreeInputSlotEnum Q (slot i)).1 (x (slot i))) = _
    rw [hslot i]
  rw [hleft]
  change (W.map inj).prod = ((vacuumBarePlanarWords P v).map inj).prod
  simp only [W,vacuumBarePlanarWords,torusFirstStep_flatMap_pair_prod]
  exact (((hpairs v).1.map fun e => inj e.1 * inj e.2)).prod_eq'
    (List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ =>
      torusFirstStep_exteriorPair_commute _ _ _ _))

end TiltedIsing.Impl.RG.Packet3

