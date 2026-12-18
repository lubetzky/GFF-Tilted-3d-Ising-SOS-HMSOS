-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopFlatQuartic
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopCanonicalSextic
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopKineticPermutation
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrderedSelections
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # The canonical sextic contour and its displacement table -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private abbrev SexticSelection := {s : Finset (Fin 6) // s.card = 4}

private theorem finRange_filter_eq_sort {n : ℕ} (S : Finset (Fin n)) :
    ((List.finRange n).filter fun i => decide (i ∈ S)) = S.sort := by
  have hpair := ((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)).filter
    (fun i => decide (i ∈ S))
  have hn := (List.nodup_finRange n).filter (fun i => decide (i ∈ S))
  refine List.Perm.eq_of_pairwise' hpair (S.pairwise_sort _) ?_
  apply List.perm_ext_iff_of_nodup hn (S.sort_nodup _) |>.mpr
  intro i
  simp

private def sexticSorted (S : SexticSelection) (i : Fin 4) : Fin 6 :=
  ((List.finRange 6).filter fun j => decide (j ∈ S.val)).getD i.val 0

private theorem sexticSorted_eq (S : SexticSelection) :
    sexticSorted S = planeTopSortedSelection S := by
  funext i
  rw [sexticSorted, finRange_filter_eq_sort]
  change S.val.sort.getD i.val 0 = S.val.orderEmbOfFin S.property i
  rw [Finset.orderEmbOfFin_apply]
  have hi : i.val < S.val.sort.length := by
    rw [Finset.length_sort, S.property]
    exact i.isLt
  exact List.getD_eq_getElem S.val.sort 0 hi
private def sexticFlatShift (e : Fin 4 → Fin 6) : Position :=
  contourOffset true 3 ((planeTopFlatFast e).getD 0 0) -
    contourOffset true 3 ((planeTopFlatFast e).getD 1 0)

private def sexticRecord (S : SexticSelection) : Option (Position × ℤ) :=
  let e := sexticSorted S
  let d := sexticFlatShift e
  if d.1 % 2 = d.2 % 2 then none else
    some (d, -(planeTopFlatSign e * planeTopQuarticColorEnumeration (contourOffset true 3 ∘ e)))

private def sexticKeys : List Position :=
  [(0, -1), (0, 1), (-1, 0), (1, 0), (-1, -2), (1, -2), (-1, 2), (1, 2)]

private theorem sexticRecords_eq :
    (Finset.univ : Finset SexticSelection).val.filterMap sexticRecord =
      ((sexticKeys.flatMap fun d => (sexticTerms d).map fun c => (d, c)) :
        Multiset (Position × ℤ)) := by
  decide

private theorem multiset_sum_map_filterMap {α β R : Type*} [AddCommMonoid R]
    (s : Multiset α) (f : α → Option β) (g : β → R) :
    ((s.filterMap f).map g).sum = (s.map fun a => (f a).elim 0 g).sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    cases ha : f a <;> simp [ha, ih]

private theorem sexticSum_flatMap (keys : List Position) (G : Position → List ℤ)
    (L : Position → ℂ) :
    ((keys.flatMap fun d => (G d).map fun c => (d, c)).map
      (fun p => (p.2 : ℂ) * L p.1)).sum =
    (keys.map fun d => ((G d).sum : ℂ) * L d).sum := by
  induction keys with
  | nil => rfl
  | cons d keys ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
    congr 1
    generalize G d = a
    induction a with
    | nil => simp
    | cons c a ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, ih]

private theorem sexticSorted_sum (L : Position → ℂ)
    (hL : ∀ d, d.1 % 2 = d.2 % 2 → L d = 0) :
    (∑ S : SexticSelection,
      let e := planeTopSortedSelection S
      (planeTopFlatSign e : ℂ) *
        (planeTopQuarticColorEnumeration (contourOffset true 3 ∘ e) : ℂ) *
        L (sexticFlatShift e)) =
      -(topSexticSignTable.map (fun dc => (dc.2 : ℂ) * L dc.1)).sum := by
  let g (dc : Position × ℤ) := (dc.2 : ℂ) * L dc.1
  have h := congrArg (fun t : Multiset (Position × ℤ) => (t.map g).sum) sexticRecords_eq
  rw [multiset_sum_map_filterMap] at h
  change (∑ S : SexticSelection, (sexticRecord S).elim 0 g) =
    ((sexticKeys.flatMap fun d => (sexticTerms d).map fun c => (d, c)).map g).sum at h
  rw [sexticSum_flatMap] at h
  have ht : (∑ S : SexticSelection, (sexticRecord S).elim 0 g) =
      (topSexticSignTable.map g).sum := by
    simpa only [topSexticSignTable, sexticKeys, List.map_map, Function.comp_def, g] using h
  rw [← ht, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [sexticRecord, sexticSorted_eq]
  split_ifs with hp
  · simp [hL _ hp]
  · simp only [Option.elim, g, Int.cast_neg, Int.cast_mul, neg_mul, neg_neg]

private theorem sexticOneContour_eq_sum (b : Bool) :
    (∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
      planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
        planeTopOrderedQuarticWeight (fun _ => 1) q) =
    ∑ e : Fin 4 ↪ Fin 6,
      (planeTopFlatSign e : ℂ) *
        (planeTopQuarticColorEnumeration (contourOffset b 3 ∘ e) : ℂ) *
        planeTopPhysicalLine (contourOffset b 3 ((planeTopFlatFast e).getD 0 0) -
          contourOffset b 3 ((planeTopFlatFast e).getD 1 0)) := by
  change (∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
    planeTopContourTerm (planeCovariance 0 0) (fun j => contourOffset b 3 j.2)
      planeTopOrderedQuarticWeight (fun _ => 1) q) = _
  rw [planeTopOneContour_tsum_eq_flat (m := 1) (contourOffset b 3)
    planeTopOrderedQuarticWeight planeTopOrderedQuarticWeight_zero_of_unpinned]
  apply Finset.sum_congr rfl
  intro e _
  rw [planeTopOrderedQuarticWeight_sum_colors _ (sub_self _)]
  rw [show (fun i => contourOffset b 3 (e i) - contourOffset b 3 (e 0)) =
    (fun i => (contourOffset b 3 ∘ e) i + (-contourOffset b 3 (e 0))) from
      funext fun _ => sub_eq_add_neg _ _]
  rw [planeTopQuarticColorEnumeration_translate]

private theorem contourOffset_vertical (i : Fin 6) :
    contourOffset false 3 i = (contourOffset true 3 i).swap := by
  fin_cases i <;> decide

private theorem sexticContour_horizontal_eq_table :
    ((24 : ℂ)⁻¹ *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets true)
          planeTopOrderedQuarticWeight (fun _ => 1) q) =
    -(topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum := by
  rw [sexticOneContour_eq_sum]
  let F (e : Fin 4 ↪ Fin 6) := (planeTopFlatSign e : ℂ) *
    (planeTopQuarticColorEnumeration (contourOffset true 3 ∘ e) : ℂ) *
    planeTopPhysicalLine (sexticFlatShift e)
  change (24 : ℂ)⁻¹ * (∑ e, F e) = _
  have hF (e : Fin 4 ↪ Fin 6) (σ : Equiv.Perm (Fin 4)) :
      F (σ.toEmbedding.trans e) = F e :=
    planeTopFlatQuartic_invariant (oneContourIndex 2) (oneContourIndex_slots 2)
      (contourOffset true 3) (fun fast => planeTopPhysicalLine
        (contourOffset true 3 (fast.getD 0 0) - contourOffset true 3 (fast.getD 1 0))) e σ
  change ((Nat.factorial 4) : ℂ)⁻¹ * (∑ e, F e) = _
  rw [planeTopOrderedSelection_average_of_invariant F hF]
  exact sexticSorted_sum planeTopPhysicalLine topPhysicalLine_zero_of_same_parity

private theorem sexticContour_vertical_eq_table :
    ((24 : ℂ)⁻¹ *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets false)
          planeTopOrderedQuarticWeight (fun _ => 1) q) =
    (topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1.swap)).sum := by
  rw [sexticOneContour_eq_sum]
  let L (d : Position) := planeTopPhysicalLine d.swap
  let F (e : Fin 4 ↪ Fin 6) := (planeTopFlatSign e : ℂ) *
    (planeTopQuarticColorEnumeration (contourOffset true 3 ∘ e) : ℂ) * L (sexticFlatShift e)
  have hF (e : Fin 4 ↪ Fin 6) (σ : Equiv.Perm (Fin 4)) :
      F (σ.toEmbedding.trans e) = F e :=
    planeTopFlatQuartic_invariant (oneContourIndex 2) (oneContourIndex_slots 2)
      (contourOffset true 3) (fun fast => L
        (contourOffset true 3 (fast.getD 0 0) - contourOffset true 3 (fast.getD 1 0))) e σ
  have he (e : Fin 4 ↪ Fin 6) :
      (planeTopFlatSign e : ℂ) * (planeTopQuarticColorEnumeration (contourOffset false 3 ∘ e) : ℂ) *
        planeTopPhysicalLine (contourOffset false 3 ((planeTopFlatFast e).getD 0 0) -
          contourOffset false 3 ((planeTopFlatFast e).getD 1 0)) = -F e := by
    simp only [Function.comp_def, contourOffset_vertical]
    rw [planeTopQuarticColorEnumeration_swap, Int.cast_neg]
    simp only [F, L, sexticFlatShift, mul_neg, neg_mul]
    rfl
  simp_rw [he]
  rw [Finset.sum_neg_distrib, mul_neg]
  change -(((Nat.factorial 4) : ℂ)⁻¹ * ∑ e, F e) = _
  rw [planeTopOrderedSelection_average_of_invariant F hF]
  have ht := sexticSorted_sum L (fun d hd => topPhysicalLine_zero_of_same_parity d.swap hd.symm)
  rw [ht, neg_neg]

/-- The two orientations of the sextic contour give the signed sextic
displacement table, including the vertical three-bond phase. -/
theorem planeTopSexticCanonical_eq_table :
    (∑ b : Bool, (24 : ℂ)⁻¹ * ((-1 / 32 ^ 2 : ℂ) * bondPrefactor b ^ 3) *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
          planeTopOrderedQuarticWeight (fun _ => 1) q) =
    (1 / 32 ^ 2 : ℂ) *
      ((topSexticSignTable.map (fun dc => (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum +
        (-(Complex.I ^ 3)) * (topSexticSignTable.map (fun dc =>
          (dc.2 : ℂ) * planeTopPhysicalLine dc.1.swap)).sum) := by
  let B (b : Bool) : ℂ := (-1 / 32 ^ 2 : ℂ) * bondPrefactor b ^ 3
  let H (b : Bool) : ℂ := ∑' q : PlaneTopContourDatum (fun _ : Fin 1 => 2) 1,
    planeTopContourTerm (planeCovariance 0 0) (planeTopSexticOffsets b)
      planeTopOrderedQuarticWeight (fun _ => 1) q
  change (∑ b : Bool, (24 : ℂ)⁻¹ * B b * H b) = _
  rw [Fintype.sum_bool]
  calc
    _ = B true * ((24 : ℂ)⁻¹ * H true) + B false * ((24 : ℂ)⁻¹ * H false) := by ring
    _ = _ := by
      dsimp only [H]
      rw [sexticContour_vertical_eq_table, sexticContour_horizontal_eq_table]
      simp only [B, bondPrefactor, ite_true, Bool.false_eq_true, ite_false, one_pow]
      ring

end TiltedIsing.Impl.Reference.GMT17Native
