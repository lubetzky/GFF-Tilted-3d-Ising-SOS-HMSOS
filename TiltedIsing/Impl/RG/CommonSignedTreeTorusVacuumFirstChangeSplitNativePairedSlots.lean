-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSlots
public import TiltedIsing.Impl.RG.TorusFirstTreesActualChartBudgets
import Mathlib.Tactic

/-! # Put the original native vacuum slots in the selected torus patch order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical

private theorem vacuumTorusInputChart_siteCoverage
    {T : RGTorusShape} {P : RGTorusPattern T} (C : TorusFirstTreesInputChart P)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let S := torusEntropyPatches_quotientPatchSupport T C.a C.b P C.selected C.black_range C.white_range
    x ∈ rgTorusPatternSupport P ↔ (∃ i, (S.black i).val = x) ∨ (∃ i, (S.white i).val = x) := by
  intro S
  let π := quotientHex (rgPeriodLattice T.basis) ∘ firstTreePatchVertexEquiv.symm
  have he := (torusFirstTrees_physicalPatchSupport T C.a C.b P C.selected C.black_range C.white_range).1
  rw [← he]
  change x ∈ (firstTreePatchSupport C.selected).image π ↔ _
  unfold firstTreePatchSupport
  rw [Finset.image_union, Finset.mem_union]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨z,⟨i,rfl⟩,hx⟩ | ⟨z,⟨i,rfl⟩,hx⟩)
    · exact Or.inl ⟨i, by simpa [π, firstTreePatchVertexEquiv, selectedPatchFourierCoord,
        blackVertex, S, torusEntropyPatches_quotientPatchSupport] using hx⟩
    · exact Or.inr ⟨i, by simpa [π, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
        selectedPatchFourierCoord, whiteVertex, S, torusEntropyPatches_quotientPatchSupport] using hx⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · refine Or.inl ⟨_,⟨i,rfl⟩,?_⟩
      simp [π, firstTreePatchVertexEquiv, selectedPatchFourierCoord, blackVertex, S,
        torusEntropyPatches_quotientPatchSupport]
    · refine Or.inr ⟨_,⟨i,rfl⟩,?_⟩
      simp [π, firstTreePatchWhitePosition, firstTreePatchVertexEquiv, selectedPatchFourierCoord,
        whiteVertex, S, torusEntropyPatches_quotientPatchSupport]

private def vacuumTorusPatchSite {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (c : Bool) (i : Fin n) :
    QuotientHexVertex (rgPeriodLattice T.basis) :=
  if c then (S.black i).val else (S.white i).val

private theorem vacuumTorusPatchSite_injective {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (c : Bool) : Function.Injective (vacuumTorusPatchSite S c) := by
  intro i j h
  cases c
  · exact S.white_injective (Subtype.ext h)
  · exact S.black_injective (Subtype.ext h)

private theorem vacuumTorus_role_colour {N m : ℕ}
    (label : Fin N → Fin m × Fin 2) (s : Finset (Fin N)) (hs : s = Finset.univ)
    (c : Bool) (j : Fin N) :
    firstTreeChoiceRole (fun l => (label l).2 != 0) s j =
      (if c then FirstTreeFieldRole.fastWhite else .fastBlack) ↔ decide ((label j).2 = 0) = c := by
  rw [hs]
  by_cases hc : (label j).2 = 0 <;> cases c <;> simp [firstTreeChoiceRole, hc]

private theorem vacuumTorus_roleFibrePatch
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J)
    (C : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (s : Finset (Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords p)))))
    (hs : s = Finset.univ) (c : Bool) :
    let words := physicalTorusOuterWords p
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) s
    let patch v := torusEntropyPatches_quotientPatchSupport T (C v).a (C v).b
      (torusFirstTreesInputPattern (p v)) (C v).selected (C v).black_range (C v).white_range
    ∃ E : {j // role j = (if c then .fastWhite else .fastBlack)} ≃ (Σ v, Fin (C v).n),
      ∀ j, (E j).1 = a.owner j.val ∧
        vacuumTorusPatchSite (patch (E j).1) c (E j).2 =
          (rgBerezinCoordinateIndex T (label j.val).1, decide ((label j.val).2 = 0)) := by
  intro words a label role patch
  let X := {j // role j = (if c then .fastWhite else .fastBlack)}
  let Y := Σ v, Fin (C v).n
  let vertex j := (rgBerezinCoordinateIndex T (label j).1, decide ((label j).2 = 0))
  let f (j : X) := (a.owner j.val, vertex j.val)
  let g (z : Y) := (z.1, vacuumTorusPatchSite (patch z.1) c z.2)
  obtain ⟨hι,hmem⟩ := vacuumTorus_nativeSlot_injective_and_mem p
  have hf : Function.Injective f := hι.comp Subtype.val_injective
  have hg : Function.Injective g := by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    have hv : v = w := congrArg Prod.fst h
    subst w
    exact congrArg (Sigma.mk v) (vacuumTorusPatchSite_injective _ _ (congrArg Prod.snd h))
  have hcover (v : Fin k) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
      x ∈ torusFirstTreesInputSupport (p v) ∧ x.2 = c ↔
        ∃ i, vacuumTorusPatchSite (patch v) c i = x := by
    have ht := vacuumTorusInputChart_siteCoverage (C v) x
    dsimp only at ht
    rw [← torusFirstTrees_inputPattern_support, ht]
    cases c
    · constructor
      · rintro ⟨⟨i,rfl⟩ | hw,hc⟩
        · change ((patch v).black i).val.2 = false at hc
          have he : true = false := ((patch v).black i).property.symm.trans hc
          cases he
        · exact hw
      · rintro ⟨i,rfl⟩
        exact ⟨Or.inr ⟨i,rfl⟩,((patch v).white i).property⟩
    · constructor
      · rintro ⟨hb | ⟨i,rfl⟩,hc⟩
        · exact hb
        · change ((patch v).white i).val.2 = true at hc
          have he : false = true := ((patch v).white i).property.symm.trans hc
          cases he
      · rintro ⟨i,rfl⟩
        exact ⟨Or.inl ⟨i,rfl⟩,((patch v).black i).property⟩
  have hfg : Set.range f = Set.range g := by
    apply Set.Subset.antisymm
    · rintro _ ⟨j,rfl⟩
      have hc := (vacuumTorus_role_colour label s hs c j.val).mp j.property
      obtain ⟨i,hi⟩ := (hcover (a.owner j.val) (vertex j.val)).mp ⟨hmem j.val,hc⟩
      exact ⟨⟨a.owner j.val,i⟩, Prod.ext rfl hi⟩
    · rintro _ ⟨⟨v,i⟩,rfl⟩
      let x := vacuumTorusPatchSite (patch v) c i
      have hx := (hcover v x).mpr ⟨i,rfl⟩
      obtain ⟨j,ho,hj⟩ := vacuumTorus_nativeSlot_exists_of_mem_support p v x hx.1
      have hc : (vertex j).2 = c := (congrArg Prod.snd hj).trans hx.2
      have hr := (vacuumTorus_role_colour label s hs c j).mpr hc
      exact ⟨⟨j,hr⟩, Prod.ext ho hj⟩
  let E : X ≃ Y := (Equiv.ofInjective f hf).trans
    ((Set.equivOfEq hfg).trans (Equiv.ofInjective g hg).symm)
  refine ⟨E, fun j => ?_⟩
  have h : g (E j) = f j := congrArg Subtype.val
    ((Equiv.ofInjective g hg).apply_symm_apply (Set.equivOfEq hfg (Equiv.ofInjective f hf j)))
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The chart's two selected patch blocks enumerate the two fast roles
in the original vacuum history. Each equivalence keeps both the owner
of the occurrence and its physical quotient position. -/
theorem vacuumTorus_nativeBBFPairedSlots
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (p : Fin k → TorusFirstTreesInput T J)
    (C : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (i : VacuumTorusTupleHistory p) :
    let words := physicalTorusOuterWords p
    let a := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.1.val
    let h := i.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role h)
    let patch v := torusEntropyPatches_quotientPatchSupport T (C v).a (C v).b
      (torusFirstTreesInputPattern (p v)) (C v).selected (C v).black_range (C v).white_range
    let q := firstTreeRoleCount role .fastBlack
    ∃ (white black : Fin q ≃ Σ v, Fin (C v).n),
      (∀ j, (white j).1 = f.blackVertex j ∧
        ((patch (white j).1).white (white j).2).val.1 =
          rgBerezinCoordinateIndex T (label (firstTreeRoleBlackSlot role h j)).1) ∧
      (∀ j, (black j).1 = f.whiteVertex j ∧
        ((patch (black j).1).black (black j).2).val.1 =
          rgBerezinCoordinateIndex T (label (firstTreeRoleWhiteSlot role h j)).1) := by
  intro words a label role h f patch q
  have hall := vacuumPlanar_bbfVacuumChoice_eq_univ i
  obtain ⟨ew,hw⟩ := vacuumTorus_roleFibrePatch p C i.1.val hall false
  obtain ⟨eb,hb⟩ := vacuumTorus_roleFibrePatch p C i.1.val hall true
  let W := firstTreeRoleFibreEnum role .fastBlack rfl
  let B := firstTreeRoleFibreEnum role .fastWhite h
  have hW (j : Fin q) : (W j).val = firstTreeRoleBlackSlot role h j := by
    simp [W, firstTreeRoleBlackSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv,
      Equiv.sigmaFiberEquiv]
  have hB (j : Fin q) : (B j).val = firstTreeRoleWhiteSlot role h j := by
    simp only [firstTreeRoleWhiteSlot, firstTreeBalancedRoleEnum, Equiv.trans_apply,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      Sum.map_inl, Sum.map_inr]
    rfl
  refine ⟨W.trans ew, B.trans eb, fun j => ?_, fun j => ?_⟩
  · obtain ⟨ho,hs⟩ := hw (W j)
    exact ⟨ho.trans (congrArg a.owner (hW j)), (congrArg Prod.fst hs).trans
      (congrArg (fun l => rgBerezinCoordinateIndex T (label l).1) (hW j))⟩
  · obtain ⟨ho,hs⟩ := hb (B j)
    exact ⟨ho.trans (congrArg a.owner (hB j)), (congrArg Prod.fst hs).trans
      (congrArg (fun l => rgBerezinCoordinateIndex T (label l).1) (hB j))⟩

end TiltedIsing.Impl.RG.Packet3

