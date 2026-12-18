-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitReferenceColumns
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPatchAnchoring
import TiltedIsing.Impl.Sos.SmallLocalityPlanarFinite

/-! # A finite alignment certificate for complete HMSOS marks

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. A balanced nonempty mark must change both occupied
and vacant cubes. This bounds its common diagonal translation using
finitely many reference heights, before testing whole sorting columns.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def markDiagonalPoint (c : Cube) : HexCoord :=
  diagProj (footprintSortCube c + (1, 1, 1))

private theorem shifted_mark_spin (N : PlaneHoneycombMatching)
    (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)) (k : ℤ) (c : Cube) :
    (hmsosPalmPlanarReference N hN).spin (c - (k,k,k)) =
      decide ((footprintSortCube c).2.2 + 1 - k ≤ matchingHeight N (markDiagonalPoint c)) := by
  have he : diagProj (footprintSortCube (c - (k,k,k)) + (1,1,1)) =
      markDiagonalPoint c := by
    ext <;> simp [markDiagonalPoint, diagProj, footprintSortCube, Prod.sub_def]
  change decide ((footprintSortCube (c - (k,k,k)) + (1,1,1)).2.2 ≤ _) = _
  rw [he]
  congr 1
  simp [footprintSortCube, Prod.sub_def]
  omega

/-- One finite matching patch suffices for all admissible representatives
of the given whole-list classes. On the patch, their possible anchors
lie in a fixed finite interval, and their full sorting columns in the
two-neighbourhood agree with the limiting reference. -/
theorem hmsosWindowAnchors_finitePatch
    (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (F : Finset HmsosPlanarDefectMark) :
    ∃ V : Finset HexVertex, ∀ (N : PlaneHoneycombMatching)
      (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)),
      (∀ v ∈ V, N.val v = M.val v) → ∀ d ∈ F, ∀ k : ℤ,
      HmsosPlanarMarkAdmissible (hmsosPalmPlanarReference N hN) (hmsosPlanarMarkShift k d) →
      ∀ c, squareOfCube c ∈ nbhd2 ((hmsosPlanarMarkShift k d).1 : Set Square) →
        (hmsosPalmPlanarReference N hN).spin c = (hmsosPalmPlanarReference M hM).spin c := by
  let C := F.biUnion Prod.snd
  let value (c : Cube) : ℤ :=
    (footprintSortCube c).2.2 + 1 - matchingHeight M (markDiagonalPoint c)
  let R : ℤ := (C.sup (fun c => (value c).natAbs) : ℕ)
  have hr (c : Cube) (hc : c ∈ C) : -R ≤ value c ∧ value c ≤ R := by
    have h : (value c).natAbs ≤ C.sup (fun c => (value c).natAbs) := Finset.le_sup (f := fun c => (value c).natAbs) hc
    have h' : ((value c).natAbs : ℤ) ≤ R := Int.ofNat_le.mpr h
    rw [Int.natCast_natAbs] at h'
    exact abs_le.mp h'
  choose W hW using fun c : Cube => hmsosMatchingHeight_finiteDependence (markDiagonalPoint c)
  let S := F.biUnion fun d => (Finset.Icc (-R) R).biUnion fun k =>
    (sosSmallLocality_nbhd2_finite _ (hmsosPlanarMarkShift k d).1.finite_toSet).toFinset
  obtain ⟨U, hU⟩ := hmsosPalmReferenceColumns_finitePatch M hM S
  refine ⟨U ∪ C.biUnion W, ?_⟩
  intro N hN hNM d hd k hs
  have extract (b : Bool) (hb : ∃ c ∈ (hmsosPlanarMarkShift k d).2,
      (hmsosPalmPlanarReference N hN).spin c = b) :
      ∃ c ∈ C, decide (value c ≤ k) = b := by
    obtain ⟨v, hv, hval⟩ := hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    have hC : c ∈ C := Finset.mem_biUnion.mpr ⟨d, hd, hc⟩
    have he := hW c N M (fun v hv => hNM v (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨c, hC, hv⟩)))
    change matchingHeight N (markDiagonalPoint c) = _ at he
    rw [shifted_mark_spin, he] at hval
    refine ⟨c, hC, ?_⟩
    convert hval using 1
    apply Bool.decide_congr
    dsimp [value]
    omega
  obtain ⟨a, ha, hav⟩ := extract true
    (hmsosPlanarMark_has_removed_cube _ _ hs)
  obtain ⟨b, hb, hbv⟩ := extract false
    (hmsosPlanarMark_has_added_cube _ _ hs)
  have hk : k ∈ Finset.Icc (-R) R := by
    have hlow := of_decide_eq_true hav
    have hhigh := of_decide_eq_false hbv
    exact Finset.mem_Icc.mpr ⟨(hr a ha).1.trans hlow,
      (lt_of_not_ge hhigh).le.trans (hr b hb).2⟩
  intro c hc
  apply hU N hN (fun v hv => hNM v (Finset.mem_union_left _ hv)) c
  exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_biUnion.mpr
    ⟨k, hk, by simpa only [Set.Finite.mem_toFinset] using hc⟩⟩

/-- A finite family in one common-list class transfers across a single
matching patch. Both admissibility and the exact selection at every
subwindow are preserved by whole-column agreement. -/
theorem hmsosWindowAnchors_transfer
    (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (F : Finset HmsosPlanarDefectMark) :
    ∃ V : Finset HexVertex, ∀ (N : PlaneHoneycombMatching)
      (hN : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)),
      (∀ v ∈ V, N.val v = M.val v) →
      ∀ (σ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference N hN)) (k : ℤ),
        σ.present = (hmsosPlanarListShift k F : Set HmsosPlanarDefectMark) →
        ∃ τ : HmsosPlanarDefectConfiguration (hmsosPalmPlanarReference M hM),
          τ.present = σ.present ∧ ∀ B,
            hmsosCommonPlanarObservation _ τ B = hmsosCommonPlanarObservation _ σ B := by
  obtain ⟨V, hV⟩ := hmsosWindowAnchors_finitePatch M hM F
  refine ⟨V, ?_⟩
  intro N hN hNM σ k hσ
  let φ := hmsosPalmPlanarReference M hM
  let ψ := hmsosPalmPlanarReference N hN
  have agree (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) :
      ∀ c, squareOfCube c ∈ nbhd2 (d.1 : Set Square) → ψ.spin c = φ.spin c := by
    have hd' := hd
    rw [hσ, Finset.mem_coe, hmsosPlanarListShift] at hd'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
    exact hV N hN hNM e he k (σ.admissible _ hd)
  let τ : HmsosPlanarDefectConfiguration φ :=
    ⟨σ.present, fun d hd =>
      hmsosPlanarMarkAdmissible_of_columnAgreement φ ψ d (σ.admissible d hd)
        (fun c hc => (agree d hd c hc).symm), σ.separated⟩
  have footprint (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) :
      footprintStackPattern φ.spin d.1 = footprintStackPattern ψ.spin d.1 := by
    have h := footprintStackPattern_eq_of_shifted_columns ψ.spin φ.spin 0 d.1
    have hzshift : diagonalShiftSupport 0 d.1 = d.1 := by
      simp [diagonalShiftSupport, show ((0, 0) : Square) = 0 from rfl]
    rw [hzshift] at h
    apply h
    intro z hz
    have hz' : z ∈ nbhd2 (d.1 : Set Square) := by
      rw [← footprintStackNeighborhood_coe]
      exact hz
    have hcol : column ψ.spin z = column φ.spin z := by
      funext t
      exact agree d hd (z.1,z.2,t) hz'
    simp only [Prod.mk_zero_zero, add_zero, sub_zero]
    rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
    exact congrArg charge hcol.symm
  refine ⟨τ, rfl, fun B => ?_⟩
  have hlist : hmsosPlanarDefectList φ τ B = hmsosPlanarDefectList ψ σ B := by
    ext d
    rw [mem_hmsosPlanarDefectList, mem_hmsosPlanarDefectList]
    change (d ∈ σ.present ∧ _) ↔ (d ∈ σ.present ∧ _)
    exact and_congr_right (fun hd => by rw [footprint d hd])
  exact congrArg (fun L => Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid L)) hlist

end
end TiltedIsing.Impl.Transfer
end
