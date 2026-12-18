-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyConditional
import Mathlib.Tactic

/-! # Restricting plane matchings to the selected interior

See the proof of Lemma 5.3 [`lem:entropy-patch`]. The finite matching is constructed from the actual
mate involution. Equal restricted matchings at the same boundary
recover the interior record, providing the injection needed to compare
the record partition function with the actual dimer partition function.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The mate involution restricted to a closed finite region is a
bijection from its black vertices to its white vertices. -/
@[expose] noncomputable def selectedPatchRegionColorEquiv
    {R : Finset HexVertex} (T : Dimers.PlaneHoneycombMatching)
    (hc : ∀ v ∈ R, T.mate v ∈ R) :
    {v : HexVertex // v ∈ R ∧ v.2 = true} ≃
      {v : HexVertex // v ∈ R ∧ v.2 = false} where
  toFun v := ⟨T.mate v.val, hc _ v.property.1,
    by rw [entropyMate_color, v.property.2]; rfl⟩
  invFun v := ⟨T.mate v.val, hc _ v.property.1,
    by rw [entropyMate_color, v.property.2]; rfl⟩
  left_inv v := Subtype.ext (T.involutive v.val)
  right_inv v := Subtype.ext (T.involutive v.val)

/-- Actual perfect matching on an enumerated closed region, obtained
by restriction of a plane sample, rather than a freely chosen filling. -/
@[expose] noncomputable def selectedPatchRegionRestriction
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (T : Dimers.PlaneHoneycombMatching) (hc : ∀ v ∈ R, T.mate v ∈ R) :
    BipartitePerfectMatching E.graph := by
  let e := E.black.trans ((selectedPatchRegionColorEquiv T hc).trans E.white.symm)
  refine ⟨e, fun i => ?_⟩
  apply (E.mem_graph_edges i (e i)).mpr
  have he : (E.white (e i)).val = T.mate (E.black i).val := by
    simp [e, selectedPatchRegionColorEquiv]
  rw [he]
  exact T.adjacent _

@[simp] theorem selectedPatchRegionRestriction_mate
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (T : Dimers.PlaneHoneycombMatching) (hc : ∀ v ∈ R, T.mate v ∈ R) (i : Fin n) :
    (E.white ((selectedPatchRegionRestriction E T hc).val i)).val =
      T.mate (E.black i).val := by
  simp [selectedPatchRegionRestriction, selectedPatchRegionColorEquiv]

/-- The finite matching determines both colors of the orientation
record on the region; no exterior choices enter this assertion. -/
theorem selectedPatchRegionRestriction_determines
    {R : Finset HexVertex} {n : ℕ} (E : HoneycombRegionEnumeration R n)
    (T U : Dimers.PlaneHoneycombMatching)
    (hT : ∀ v ∈ R, T.mate v ∈ R) (hU : ∀ v ∈ R, U.mate v ∈ R)
    (he : selectedPatchRegionRestriction E T hT = selectedPatchRegionRestriction E U hU) :
    ∀ v ∈ R, T.val v = U.val v := by
  have hb (v : HexVertex) (hv : v ∈ R) (hc : v.2 = true) : T.mate v = U.mate v := by
    let i := E.black.symm ⟨v,hv,hc⟩
    have hi : (E.black i).val = v := congrArg Subtype.val (E.black.apply_symm_apply _)
    have hh := congrArg (fun M : BipartitePerfectMatching E.graph => (E.white (M.val i)).val) he
    simpa only [selectedPatchRegionRestriction_mate, hi] using hh
  intro v hv
  apply planeMatching_orientation_eq_of_mate_eq
  by_cases hc : v.2 = true
  · exact hb v hv hc
  · have hvfalse : v.2 = false := by cases h : v.2 <;> simp_all
    have hm : (T.mate v).2 = true := by rw [entropyMate_color, hvfalse]; rfl
    have hh := hb (T.mate v) (hT v hv) hm
    rw [T.involutive] at hh
    have hh' := congrArg U.mate hh
    exact (U.involutive (T.mate v)).symm.trans hh'.symm

/-- At fixed boundary crossings, equal finite interior matchings imply
equal interior records. The common finite-region enumeration may be
chosen from any one sample with that boundary. -/
theorem selectedPatchRestriction_record_injective (L : ℕ) (T U : Dimers.PlaneHoneycombMatching)
    (hη : entropyBoundaryRecord L T = entropyBoundaryRecord L U)
    {n : ℕ} (E : HoneycombRegionEnumeration (entropyInterior L T) n)
    (hU : ∀ v ∈ entropyInterior L T, U.mate v ∈ entropyInterior L T)
    (he : selectedPatchRegionRestriction E T (entropyInterior_closed L T) =
      selectedPatchRegionRestriction E U hU) :
    entropyInteriorRecord L T = entropyInteriorRecord L U := by
  have hD := entropyInterior_eq_of_crossings_eq L T U
    (entropyCrossings_eq_of_boundaryRecord_eq L T U hη)
  have hor := selectedPatchRegionRestriction_determines E T U
    (entropyInterior_closed L T) hU he
  funext v
  by_cases hi : v.val ∈ entropyInterior L T
  · have hiT := (mem_entropyInterior L T v.val).mp hi
    have hiU := (mem_entropyInterior L U v.val).mp (hD ▸ hi)
    simp only [entropyInteriorRecord, if_pos hiT.2, if_pos hiU.2, hor v.val hi]
  · have hiT : T.mate v.val ∉ entropySquare L :=
      fun hh => hi ((mem_entropyInterior L T v.val).mpr ⟨v.property,hh⟩)
    have hiU : U.mate v.val ∉ entropySquare L := fun hh => hi (hD ▸
      ((mem_entropyInterior L U v.val).mpr ⟨v.property,hh⟩))
    simp only [entropyInteriorRecord, if_neg hiT, if_neg hiU]

end TiltedIsing.Impl.RG
