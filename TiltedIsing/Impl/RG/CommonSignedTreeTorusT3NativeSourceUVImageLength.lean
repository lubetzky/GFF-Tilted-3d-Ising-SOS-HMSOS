-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumDistinctVacuumTailBudgets
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedLiftIndex
import Mathlib.Tactic

/-! # Nonzero source images lie on the long planar branch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Once the prescribed source anchors lie within half a systole of the
first anchor, a regular lift of length less than a quarter systole
uses those original source positions. Thus the regular nonzero
source images can spend the long planar reserve. The argument applies
to all labelled marks, even repeated ones. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem VacuumRegularAllocatedHistory.image_eq_zero_of_short
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E}
    (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT)
    (hclose : ∀ j, dist (jetShellSite (e j).val.1) (jetShellSite (e 0).val.1) ≤ vacuumTreeSystole T / 2)
    (hshort : a.treeLength hT u < vacuumTreeSystole T / 4) :
    u.val.2 = 0 := by
  let R := vacuumRegularLiftReference D T hT e a.1 a.2.1
  let γ := Fin.cons (α := fun _ => rgPeriodLattice T.basis) 0 u.val.2
  let p (j : Fin (m+1)) := (e j).val.1 + (γ j).val
  have hAnchor (j : Fin (m+1)) : jetShellSite (p j) ∈ a.liftedSupport hT u := by
    have hmem : blackVertex (R.source j).1 ∈ (R.endpoint (a.1 j)).support := by
      rw [← vacuumPlanar_bareWords_mem_iff_support]
      unfold vacuumBarePlanarWords
      apply List.mem_flatMap.mpr
      exact ⟨torusFirstStepSourceEdge (R.source j), Finset.mem_toList.mpr (R.incident j), by
        simp [torusFirstStepSourceEdge]⟩
    have hshift : (γ j).val - (u.val.1 (a.1 j)).val = (R.source j).1 - (e j).val.1 :=
      congrArg Subtype.val (u.property j)
    have hp : (R.source j).1 + (u.val.1 (a.1 j)).val = p j := by
      dsimp only [p]
      have hh := congrArg (fun t : HexCoord => t + ((u.val.1 (a.1 j)).val + (e j).val.1)) hshift
      convert hh.symm using 1 <;> abel
    exact Set.mem_iUnion.mpr ⟨a.1 j, ⟨⟨blackVertex (R.source j).1, hmem⟩, congrArg jetShellSite hp⟩⟩
  have hp₀ : p 0 = (e 0).val.1 := by simp [p, γ]
  have hbounded : Bornology.IsBounded (a.liftedSupport hT u) :=
    (Set.finite_iUnion (fun _ => Set.finite_range _)).isBounded
  funext i
  change u.val.2 i = 0
  by_contra hne
  have hlift := (Metric.dist_le_diam_of_mem hbounded (hAnchor i.succ) (hAnchor 0)).trans
    (a.diam_liftedSupport_le_treeLength hT u)
  rw [hp₀] at hlift
  have hperiod : vacuumTreeSystole T ≤ dist (jetShellSite (p i.succ)) (jetShellSite (e i.succ).val.1) := by
    rw [vacuumTree_distance_eq]
    simpa only [p, γ, Fin.cons_succ, add_sub_cancel_left] using
      (vacuumTreeSystole_spec T).2 (u.val.2 i) hne
  have htri := dist_triangle (jetShellSite (p i.succ)) (jetShellSite (e 0).val.1)
    (jetShellSite (e i.succ).val.1)
  rw [dist_comm (jetShellSite (e 0).val.1) (jetShellSite (e i.succ).val.1)] at htri
  obtain ⟨v, _, hv⟩ := (vacuumTreeSystole_spec T).1
  have hsys : 0 ≤ vacuumTreeSystole T := hv.symm ▸ momentumNorm_nonneg _
  linarith only [hperiod, htri, hlift, hshort, hclose i.succ, hsys]

/-- A size threshold depending only on the finite source set and the
shape bound sends every nonzero source image to the long planar branch.
The threshold is common to all source orders and all connected orders. -/
theorem physicalT3_nativeUV_nonzeroImage_long_of_largeScale
    (H : ℝ) (hH : 0 < H) (E : Finset CoefficientRgEdge) :
    ∃ N₀ : ℕ, ∀ {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
      {T : RGTorusShape} (hT : T ∈ D.tori), D.shapeConstant ≤ H → N₀ ≤ T.scale →
      ∀ {k m : ℕ} {e : Fin (m+1) → E}
        (a : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : a.Lifts hT),
        u.val.2 ≠ 0 → vacuumTreeSystole T / 4 ≤ a.treeLength hT u := by
  obtain ⟨N₀, hN₀⟩ := vacuumPlanar_twoSourceDisplacement_le_halfPeriod_eventually (6*H) (by positivity) E
  refine ⟨N₀, ?_⟩
  intro Ξ _ D T hT hShape hN k m e a u himage
  apply le_of_not_gt
  intro hshort
  apply himage
  refine a.image_eq_zero_of_short hT u (fun j => ?_) hshort
  have hd := hN₀ T hN (e 0) (e j)
  rw [vacuumTree_distance_eq]
  have he : momentumNorm (rgIntegerDisplacement (anchor (e j).val - anchor (e 0).val)) =
      momentumNorm (rgIntegerDisplacement ((e j).val.1 - (e 0).val.1)) := by
    rw [anchor_eq, anchor_eq]
    unfold momentumNorm
    congr 1
    simp only [rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub,
      Int.cast_sub, Int.cast_neg, pow_two]
    ring
  rw [he] at hd
  have hbound := vacuumTreeSystole_quarter_ge D hT hShape
  refine hd.trans ?_
  rw [show (6*H)⁻¹ * (T.scale : ℝ) / 2 = 2*((T.scale : ℝ)/(24*H)) by
    field_simp [hH.ne']
    ring]
  linarith only [hbound]

end TiltedIsing.Impl.RG.Packet3
