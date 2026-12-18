-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchRecordWeight
import Mathlib.Tactic

/-! # From record weights to actual dimer partition functions

See the proof of Lemma 5.3 [`lem:entropy-patch`]. Internal records with fixed crossing data inject into
perfect matchings of the actual boundary-deleted region. Their weights
are the literal products of the frozen honeycomb edge weights.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The record edge product is exactly the weight of the restricted
perfect matching in the source finite-region partition function. -/
theorem selectedPatchInteriorWeight_eq_matchingWeight (L : ℕ)
    (w : LiquidHoneycombWeights) (T : Dimers.PlaneHoneycombMatching)
    {n : ℕ} (E : HoneycombRegionEnumeration (entropyInterior L T) n) :
    selectedPatchInteriorWeight L w (entropyInteriorRecord L T) =
      ∏ i, planeEdgeWeight w (E.black i).val.1
        (E.white ((selectedPatchRegionRestriction E T (entropyInterior_closed L T)).val i)).val.1 := by
  let f : entropySquare L → ℝ := fun v => if v.val.2 = true then
    (entropyInteriorRecord L T v).elim 1 (planeOrientationWeight w) else 1
  let s : Finset (entropySquare L) := Finset.univ.filter fun v =>
    v.val ∈ entropyInterior L T ∧ v.val.2 = true
  have hsub : (∏ v ∈ s, f v) = ∏ v : entropySquare L, f v := by
    apply Finset.prod_subset (Finset.subset_univ s)
    intro v _ hv
    have hv' : ¬(v.val ∈ entropyInterior L T ∧ v.val.2 = true) := by simpa [s] using hv
    by_cases hc : v.val.2 = true
    · have hi : T.mate v.val ∉ entropySquare L := fun hh =>
        hv' ⟨(mem_entropyInterior L T v.val).mpr ⟨v.property,hh⟩,hc⟩
      simp [f, hc, entropyInteriorRecord, hi]
    · simp [f, hc]
  change (∏ v : entropySquare L, f v) = _
  rw [← hsub]
  symm
  apply Finset.prod_bij (fun i _ =>
    (⟨(E.black i).val, ((mem_entropyInterior L T _).mp (E.black i).property.1).1⟩ : entropySquare L))
  · intro i _
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (E.black i).property
  · intro i _ j _ he
    apply E.black.injective
    exact Subtype.ext (congrArg (fun v : entropySquare L => v.val) he)
  · intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    refine ⟨E.black.symm ⟨v.val,hv'⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    exact congrArg (fun v : {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} => v.val)
      (E.black.apply_symm_apply ⟨v.val,hv'⟩)
  · intro i _
    rw [selectedPatchRegionRestriction_mate]
    have hi := (mem_entropyInterior L T _).mp (E.black i).property.1
    have hb : (E.black i).val = blackVertex (E.black i).val.1 :=
      Prod.ext rfl (E.black i).property.2
    change planeEdgeWeight w (E.black i).val.1 (T.mate (E.black i).val).1 = _
    have hm : (T.mate (E.black i).val).1 =
        honeycombNeighborCoord (E.black i).val.1 (T.val (E.black i).val) := by
      rw [hb]
      rfl
    rw [hm, planeEdgeWeight_neighbor]
    simp only [f, (E.black i).property.2, if_true,
      entropyInteriorRecord, if_pos hi.2, Option.elim_some]
    rfl

/-- Realizable internal records at fixed crossing data. -/
@[expose] def SelectedPatchBoundaryFilling (L : ℕ)
    (b : entropyBoundary L → Option (Fin 3)) :=
  {a : entropySquare L → Option (Fin 3) // SelectedPatchRecordRealizable L (a,b)}

noncomputable instance selectedPatchBoundaryFillingFintype (L : ℕ)
    (b : entropyBoundary L → Option (Fin 3)) : Fintype (SelectedPatchBoundaryFilling L b) := by
  classical
  exact inferInstanceAs (Fintype {a : entropySquare L → Option (Fin 3) //
    SelectedPatchRecordRealizable L (a,b)})

/-- A plane representative of a realizable filling. Only its recorded
interior enters the resulting finite perfect matching. -/
@[expose] noncomputable def selectedPatchFillingRepresentative {L : ℕ}
    {b : entropyBoundary L → Option (Fin 3)} (a : SelectedPatchBoundaryFilling L b) :
    Dimers.PlaneHoneycombMatching := a.property.choose

theorem selectedPatchFillingRepresentative_records {L : ℕ}
    {b : entropyBoundary L → Option (Fin 3)} (a : SelectedPatchBoundaryFilling L b) :
    entropyInteriorRecord L (selectedPatchFillingRepresentative a) = a.val ∧
      entropyBoundaryRecord L (selectedPatchFillingRepresentative a) = b :=
  a.property.choose_spec

theorem selectedPatchFillingRepresentative_region (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching)
    (a : SelectedPatchBoundaryFilling L (entropyBoundaryRecord L T)) :
    entropyInterior L (selectedPatchFillingRepresentative a) = entropyInterior L T :=
  entropyInterior_eq_of_crossings_eq L _ T
    (entropyCrossings_eq_of_boundaryRecord_eq L _ T
      (selectedPatchFillingRepresentative_records a).2)

theorem selectedPatchFillingRepresentative_closed (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching)
    (a : SelectedPatchBoundaryFilling L (entropyBoundaryRecord L T)) :
    ∀ v ∈ entropyInterior L T,
      (selectedPatchFillingRepresentative a).mate v ∈ entropyInterior L T := by
  rw [← selectedPatchFillingRepresentative_region L T a]
  exact entropyInterior_closed L _

/-- Inject the actual realizable filling records into perfect matchings
of the actual selected region. -/
@[expose] noncomputable def selectedPatchFillingMatching (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) {n : ℕ}
    (E : HoneycombRegionEnumeration (entropyInterior L T) n)
    (a : SelectedPatchBoundaryFilling L (entropyBoundaryRecord L T)) :
    BipartitePerfectMatching E.graph :=
  selectedPatchRegionRestriction E (selectedPatchFillingRepresentative a)
    (selectedPatchFillingRepresentative_closed L T a)

theorem selectedPatchFillingMatching_injective (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) {n : ℕ}
    (E : HoneycombRegionEnumeration (entropyInterior L T) n) :
    Function.Injective (selectedPatchFillingMatching L T E) := by
  intro a b he
  let U := selectedPatchFillingRepresentative a
  let V := selectedPatchFillingRepresentative b
  have haD : entropyInterior L U = entropyInterior L T := selectedPatchFillingRepresentative_region L T a
  have hbD : entropyInterior L V = entropyInterior L T := selectedPatchFillingRepresentative_region L T b
  have hor := selectedPatchRegionRestriction_determines E U V
    (selectedPatchFillingRepresentative_closed L T a)
    (selectedPatchFillingRepresentative_closed L T b) he
  have hrec : entropyInteriorRecord L U = entropyInteriorRecord L V := by
    funext v
    by_cases hi : v.val ∈ entropyInterior L T
    · have hiU := (mem_entropyInterior L U v.val).mp (haD ▸ hi)
      have hiV := (mem_entropyInterior L V v.val).mp (hbD ▸ hi)
      simp only [entropyInteriorRecord, if_pos hiU.2, if_pos hiV.2, hor v.val hi]
    · have hiU : U.mate v.val ∉ entropySquare L := fun hh => hi (haD ▸
        ((mem_entropyInterior L U v.val).mpr ⟨v.property,hh⟩))
      have hiV : V.mate v.val ∉ entropySquare L := fun hh => hi (hbD ▸
        ((mem_entropyInterior L V v.val).mpr ⟨v.property,hh⟩))
      simp only [entropyInteriorRecord, if_neg hiU, if_neg hiV]
  apply Subtype.ext
  exact (selectedPatchFillingRepresentative_records a).1.symm.trans
    (hrec.trans (selectedPatchFillingRepresentative_records b).1)

theorem selectedPatchFillingMatching_weight (L : ℕ)
    (w : LiquidHoneycombWeights) (T : Dimers.PlaneHoneycombMatching) {n : ℕ}
    (E : HoneycombRegionEnumeration (entropyInterior L T) n)
    (a : SelectedPatchBoundaryFilling L (entropyBoundaryRecord L T)) :
    selectedPatchInteriorWeight L w a.val =
      ∏ i, planeEdgeWeight w (E.black i).val.1
        (E.white ((selectedPatchFillingMatching L T E a).val i)).val.1 := by
  rw [← (selectedPatchFillingRepresentative_records a).1]
  let U := selectedPatchFillingRepresentative a
  have hD := selectedPatchFillingRepresentative_region L T a
  have hgen (R : Finset HexVertex) (hR : entropyInterior L U = R)
      (E' : HoneycombRegionEnumeration R n) (hc : ∀ v ∈ R, U.mate v ∈ R) :
      selectedPatchInteriorWeight L w (entropyInteriorRecord L U) =
        ∏ i, planeEdgeWeight w (E'.black i).val.1
          (E'.white ((selectedPatchRegionRestriction E' U hc).val i)).val.1 := by
    subst R
    exact selectedPatchInteriorWeight_eq_matchingWeight L w U E'
  exact hgen _ hD E (selectedPatchFillingRepresentative_closed L T a)

/-- The realizable record partition sum is bounded by the actual
weighted dimer partition function, without a Gibbs premise. -/
theorem selectedPatchRecordPartition_le_regionPartition (L : ℕ)
    (w : LiquidHoneycombWeights) (T : Dimers.PlaneHoneycombMatching) :
    selectedPatchRecordPartition L w (entropyBoundaryRecord L T) ≤
      entropyRegionPartition (entropyInteriorEnumeration L T) (entropyInteriorKernel L T w) := by
  classical
  let E := entropyInteriorEnumeration L T
  have he : selectedPatchRecordPartition L w (entropyBoundaryRecord L T) =
      ∑ a : SelectedPatchBoundaryFilling L (entropyBoundaryRecord L T),
        selectedPatchInteriorWeight L w a.val := by
    exact selectedPatch_sum_subtype _ _
  rw [he]
  apply Finset.sum_le_sum_of_injOn (selectedPatchFillingMatching L T E)
    (selectedPatchFillingMatching_injective L T E).injOn (Finset.subset_univ _)
  · intro a _
    exact (selectedPatchFillingMatching_weight L w T E a).le
  · intro M _ _
    apply Finset.prod_nonneg
    intro i _
    have hadj := (E.mem_graph_edges i (M.val i)).mp (M.property i)
    have hb : (E.black i).val = blackVertex (E.black i).val.1 :=
      Prod.ext rfl (E.black i).property.2
    rw [hb] at hadj
    obtain ⟨r, hr⟩ := (honeycomb_adj_black_iff _ _).mp hadj
    change 0 ≤ planeEdgeWeight w (E.black i).val.1 (E.white (M.val i)).val.1
    rw [congrArg (fun v : HexVertex => v.1) hr]
    change 0 ≤ planeEdgeWeight w (E.black i).val.1 (honeycombNeighborCoord (E.black i).val.1 r)
    rw [planeEdgeWeight_neighbor]
    exact (selectedPatchOrientationWeight_pos w r).le

end TiltedIsing.Impl.RG
