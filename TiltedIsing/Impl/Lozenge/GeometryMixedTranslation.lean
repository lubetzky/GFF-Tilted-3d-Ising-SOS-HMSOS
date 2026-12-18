-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedFamilyCovariance

/-! # Translation covariance of actual mixed coefficients

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]. All lattice translations act on references, supports,
complete footprints and deterministic witnesses; the actual activities
are invariant under the resulting preimage equivalence.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Lattice translation on the full transverse-support carrier. -/
def latticeSupportEquiv (v : Cube) : Finset Square ≃ Finset Square where
  toFun := latticeShiftSupport v
  invFun := latticeShiftSupport (-v)
  left_inv := latticeShiftSupport_inverse v
  right_inv := by intro D; simpa using latticeShiftSupport_inverse (-v) D

theorem isPlanarDefectSupport_latticeShift (v : Cube) {D : Finset Square}
    (hD : IsPlanarDefectSupport D) : IsPlanarDefectSupport (latticeShiftSupport v D) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.1
    exact ⟨x - (v.1, v.2.1), (mem_latticeShiftSupport v D _).mpr (by simpa using hx)⟩
  · intro x y hx hy
    have hx' := (mem_latticeShiftSupport v D x).mp hx
    have hy' := (mem_latticeShiftSupport v D y).mp hy
    have hp := hD.2 hx' hy'
    have hmap {a b : Square}
        (p : Relation.ReflTransGen (fun u w => u ∈ (D : Set Square) ∧ w ∈ (D : Set Square) ∧
          SqStarAdj u w) a b) :
        Relation.ReflTransGen (fun u w => u ∈ (latticeShiftSupport v D : Set Square) ∧
          w ∈ (latticeShiftSupport v D : Set Square) ∧ SqStarAdj u w)
          (a - (v.1, v.2.1)) (b - (v.1, v.2.1)) := by
      induction p with
      | refl => exact .refl
      | @tail b c p hbc ih =>
        apply ih.tail
        refine ⟨(mem_latticeShiftSupport v D _).mpr (by simpa using hbc.1),
          (mem_latticeShiftSupport v D _).mpr (by simpa using hbc.2.1), ?_⟩
        simpa [SqStarAdj, Prod.sub_def, Prod.ext_iff] using hbc.2.2
    simpa only [add_sub_cancel_right] using hmap hp

theorem footprintIncompatible_latticeShift (v : Cube) (D E : Finset Square) :
    footprintIncompatible (latticeShiftSupport v D) (latticeShiftSupport v E) ↔
      footprintIncompatible D E := by
  unfold footprintIncompatible
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x + (v.1,v.2.1), (mem_latticeShiftSupport v D x).mp hx,
      y + (v.1,v.2.1), (mem_latticeShiftSupport v E y).mp hy, ?_⟩
    simpa [SqStarAdj, Prod.ext_iff, Prod.add_def] using hxy
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x - (v.1,v.2.1), (mem_latticeShiftSupport v D _).mpr (by simpa using hx),
      y - (v.1,v.2.1), (mem_latticeShiftSupport v E _).mpr (by simpa using hy), ?_⟩
    simpa [SqStarAdj, Prod.ext_iff, Prod.sub_def] using hxy

theorem hmsosDefectActivity_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (β : ℝ) (D : Finset Square) :
    hmsosDefectActivity (latticeShiftReference v φ) β (latticeShiftSupport v D) =
      hmsosDefectActivity φ β D := by
  have hh : TiltedIsing.columnHeight (latticeShiftReference v φ).spin =
      latticeShiftHeight v (TiltedIsing.columnHeight φ.spin) := by
    funext x
    exact latticeShiftReference_column v φ x
  unfold hmsosDefectActivity
  rw [hh]
  apply tsum_congr
  intro E
  rw [← hmsosPreimageCount_latticeShift]

/-- Unrestricted mixed coefficients commute with every lattice
translation of the projected pattern (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). The result
holds for all finite patterns, hence in particular connected ones. -/
theorem mixedCoefficient_translation (v : Cube) (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (P : Finset (HexVertex × HexVertex)) :
    mixedCoefficient (latticeShiftReference v φ) β hR (translatedPattern (-diagProj v) P) =
      mixedCoefficient φ β hR P := by
  let e := latticeSupportEquiv v
  let a := edgeTranslationEquiv (-diagProj v)
  have hd (D : Finset Square) : IsPlanarDefectSupport (e D) ↔ IsPlanarDefectSupport D := by
    constructor
    · intro hD
      have hi := isPlanarDefectSupport_latticeShift (-v) hD
      change IsPlanarDefectSupport (latticeShiftSupport (-v) (latticeShiftSupport v D)) at hi
      simpa only [latticeShiftSupport_inverse] using hi
    · exact isPlanarDefectSupport_latticeShift v
  have hs (F : Finset (Finset Square)) :
      IsPlanarMixedSummand (latticeShiftReference v φ) β hR (translatedPattern (-diagProj v) P)
          (e.finsetCongr F) ↔ IsPlanarMixedSummand φ β hR P F :=
    mixedSummand_transport_iff φ (latticeShiftReference v φ) β hR P e a hd
      (footprintIncompatible_latticeShift v) F (fun D _ => enlargedPattern_latticeShift v φ β hR D)
  unfold mixedCoefficient
  rw [← e.finsetCongr.tsum_eq]
  apply tsum_congr
  intro F
  simp only [hs]
  split_ifs
  · rw [Equiv.finsetCongr_apply, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro D _
    exact hmsosDefectActivity_latticeShift v φ β D
  · rfl

end
end TiltedIsing.Impl.Lozenge
