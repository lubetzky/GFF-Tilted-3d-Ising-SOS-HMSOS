-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedRecords
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPairedRecords
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSexticTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopExternalColors
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrderedSelections
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # The signed two-cross table with its exact multiplicities -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private abbrev PairSelection := {s : Finset (Fin 8) // s.card = 4}

private def pairSorted (S : PairSelection) (i : Fin 4) : Fin 8 :=
  ((List.finRange 8).filter fun j => decide (j ∈ S.val)).getD i.val 0

private theorem pairSorted_eq (S : PairSelection) :
    pairSorted S = planeTopSortedSelection S := by
  funext i
  rw [pairSorted, finRange_filter_eq_sort]
  change S.val.sort.getD i.val 0 = S.val.orderEmbOfFin S.property i
  rw [Finset.orderEmbOfFin_apply]
  have hi : i.val < S.val.sort.length := by
    rw [Finset.length_sort, S.property]
    exact i.isLt
  exact List.getD_eq_getElem S.val.sort 0 hi

private theorem pairRecords_count (r : Fin 4) :
    (Finset.univ : Finset PairSelection).val.bind
      (fun S => (pairRecords (pairSorted S) (plaquetteOffset r) : Multiset PairRecord)) =
    (pairedTermsAtParity (plaquetteOffset r) : Multiset PairRecord) := by
  fin_cases r <;> decide +kernel

private theorem sum_bind_map {α β R : Type*} [AddCommMonoid R]
    (s : Multiset α) (f : α → Multiset β) (g : β → R) :
    ((s.bind f).map g).sum = (s.map fun a => ((f a).map g).sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, ih]

private theorem sum_paired_records_at (r : Fin 4) :
    (∑ S : PairSelection,
      ((pairRecords (planeTopSortedSelection S) (plaquetteOffset r)).map pairRecordValue).sum) =
    ((pairedTermsAtParity (plaquetteOffset r)).map pairRecordValue).sum := by
  have h := congrArg (fun s : Multiset PairRecord => (s.map pairRecordValue).sum)
    (pairRecords_count r)
  rw [sum_bind_map] at h
  simpa only [Finset.sum, pairSorted_eq, Multiset.map_coe, Multiset.sum_coe] using h

private theorem pairRecord_group_aux (terms : List PairRecord) (keys : Finset (Position × Position))
    (hk : ∀ t ∈ terms, t.1 ∈ keys) (F : Position × Position → ℂ) :
    (terms.map fun t => (t.2 : ℂ) * F t.1).sum =
    ∑ k ∈ keys, (sumOnKey terms k : ℂ) * F k := by
  classical
  induction terms with
  | nil => simp [sumOnKey]
  | cons h terms ih =>
    have hh : h.1 ∈ keys := hk h (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, ih (fun t ht => hk t (List.mem_cons_of_mem _ ht))]
    have he (k : Position × Position) :
        (sumOnKey (h :: terms) k : ℂ) * F k =
          (if h.1 = k then (h.2 : ℂ) * F h.1 else 0) +
            (sumOnKey terms k : ℂ) * F k := by
      by_cases h' : h.1 = k <;> simp [sumOnKey, h', add_mul]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    congr 1
    symm
    let G (k : Position × Position) : ℂ := if h.1 = k then (h.2 : ℂ) * F h.1 else 0
    have hsingle : (∑ k ∈ keys, G k) = G h.1 :=
      Finset.sum_eq_single_of_mem h.1 hh (fun k _ hk => ite_eq_right (Ne.symm hk))
    simpa only [G, ite_eq_left rfl] using hsingle

private theorem sum_map_filter_nonzero (terms : List PairRecord) (F : Position × Position → ℂ) :
    ((terms.filter fun t => t.2 != 0).map (fun t => (t.2 : ℂ) * F t.1)).sum =
      (terms.map fun t => (t.2 : ℂ) * F t.1).sum := by
  induction terms with
  | nil => rfl
  | cons t terms ih =>
    by_cases h : t.2 = 0 <;> simp [h, ih]

private theorem pairRecord_group_of_nodup (terms : List PairRecord) (F : Position × Position → ℂ)
    (hn : (terms.map Prod.fst).eraseDups.Nodup) :
    (terms.map fun t => (t.2 : ℂ) * F t.1).sum =
    ((((terms.map Prod.fst).eraseDups.map fun k => (k, sumOnKey terms k)).filter
      fun t => t.2 != 0).map fun t => (t.2 : ℂ) * F t.1).sum := by
  classical
  let L := (terms.map Prod.fst).eraseDups
  have hmem (t : PairRecord) (ht : t ∈ terms) : t.1 ∈ L.toFinset := by
    simpa only [L, List.mem_toFinset, List.mem_eraseDups] using
      (List.mem_map_of_mem (f := Prod.fst) ht)
  rw [pairRecord_group_aux terms L.toFinset hmem F, sum_map_filter_nonzero, List.map_map]
  exact List.sum_toFinset _ hn

/-- The canonical two-plaquette order with the external factorial
equals the displacement table with each correlation counted once
per signed pairing. -/
theorem planeTopPairCanonical_eq_table :
    ((24 : ℂ)⁻¹ *
      ∑' q : PlaneTopContourDatum (fun _ : Fin 2 => 1) 1,
        planeTopContourTerm (planeCovariance 0 0) (planeTopPlaquetteOffsets 1)
          planeTopOrderedQuarticWeight (fun _ => 1) q) =
    (topPairedSignTable.map (fun dc =>
      (dc.2 : ℂ) * ∑' x, planeTopCorrelationTerm dc.1.1 dc.1.2 x)).sum := by
  rw [planeTopPairContour_sorted]
  simp_rw [(pairFlatTerm_hasSum _).tsum_eq]
  rw [Finset.sum_comm]
  simp_rw [sum_paired_records_at]
  let terms := squareSites.flatMap pairedTermsAtParity
  let F (p : Position × Position) := ∑' t, planeTopCorrelationTerm p.1 p.2 t
  have h : (∑ r : Fin 4, ((pairedTermsAtParity (plaquetteOffset r)).map pairRecordValue).sum) =
      (terms.map pairRecordValue).sum := by
    rw [Fin.sum_univ_four]
    simp only [terms, squareSites, List.flatMap_cons, List.flatMap_nil,
      List.map_append, List.map_nil, List.sum_append, List.sum_nil, add_zero]
    rw [show plaquetteOffset 0 = (0, 0) from rfl, show plaquetteOffset 1 = (1, 0) from rfl,
      show plaquetteOffset 2 = (0, 1) from rfl, show plaquetteOffset 3 = (1, 1) from rfl]
    abel
  rw [h]
  apply pairRecord_group_of_nodup terms F
  decide

end TiltedIsing.Impl.Reference.GMT17Native
