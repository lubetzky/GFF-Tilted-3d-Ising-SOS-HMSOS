-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartVolume
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCodeAction

/-! # Exact spatial reindexing of the finite SOS chart laws -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The actual finite diagonal Gibbs law decorated by all complete
queries at a specified embedded chart cutoff. -/
def sosHistoryChartRecordLaw {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (hβ : 0 < β) (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalHistoryChartSystem n a b β r o) : ProbabilityMeasure SosHistoryJointRecord :=
  (sosPhysicalDiagonalLaw β hβ (fun q W =>
    let p := (sosPhysicalDiagonalHistoryEquiv n a b).symm q
    (C p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B W p.2)).map
      sosHistoryJointRecordEquiv

private theorem translatedWindow_inverse (u : HexCoord) (A : Finset HexVertex) :
    (A.image (translateHex u)).image (translateHex (-u)) = A := by
  rw [Finset.image_image]
  have he : (translateHex (-u) ∘ translateHex u) = id := by
    funext v
    rcases v with ⟨v, c⟩
    simp [translateHex]
  rw [he, Finset.image_id]

/-- Spatial translation of the entire finite record is reindexing of the
same complete Gibbs law with the shifted chart center. -/
theorem sosHistoryChartRecordLaw_map_shift {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (hβ : 0 < β) (B : SosEnlargedCoefficientScales n a b β) (u : HexCoord)
    (C : SosPhysicalHistoryChartSystem n a b β r o)
    (D : SosPhysicalHistoryChartSystem n a b β r (o + realHex (-u))) :
    ((sosHistoryChartRecordLaw hβ B C : Measure SosHistoryJointRecord).map
      (sosHistoryJointSpatialShift u)) = (sosHistoryChartRecordLaw hβ B D : Measure _) := by
  let v : Cube := (u.1,u.2,0)
  have hv : diagProj v = u := by simp [v, diagProj]
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let f (q : PhysicalSosDiagonalOrbit n a b) (A : Finset HexVertex) :=
    let p := e.symm q
    (C p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2
  let g (q : PhysicalSosDiagonalOrbit n a b) (A : Finset HexVertex) :=
    let p := e.symm q
    (D p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B A p.2
  let T := sosHistoryJointRecordEquiv
  let s := sosHistoryJointSpatialShift u
  let τ : SosHistoryJointData → SosHistoryJointData := T.symm ∘ s ∘ T
  have hs := (sosHistoryJointSpatialShift_continuous u).measurable
  have hτ : Measurable τ := T.symm.measurable.comp (hs.comp T.measurable)
  have hq (q : PhysicalSosDiagonalOrbit n a b) :
      τ (sosPhysicalDiagonalObservation f q) =
        sosPhysicalDiagonalObservation g (physicalSosDiagonalTranslate (-v) q) := by
    apply T.injective
    change T (T.symm (s (T (sosPhysicalDiagonalObservation f q)))) = _
    rw [T.apply_symm_apply]
    funext i
    cases i with
    | inl a =>
      change (sosPhysicalDiagonalObservation f q).1 (translatedEdge u a) =
        (sosPhysicalDiagonalObservation g (physicalSosDiagonalTranslate (-v) q)).1 a
      rw [sosPhysicalDiagonalObservation_reference_shift f g v q a, hv]
    | inr A =>
      change Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift v))
            (f q (A.image (translateHex u))) =
        g (physicalSosDiagonalTranslate (-v) q) A
      let p := e.symm q
      let p' := e.symm (physicalSosDiagonalTranslate (-v) q)
      have hp := e.apply_symm_apply q
      have he := sosPhysicalDiagonalHistory_completeObservation_shift v B p
        (A.image (translateHex u)) (C p.1)
      change ∀ D : SosPhysicalRadiusHistoryChart (sosPhysicalImageReference
          (e.symm (physicalSosDiagonalTranslate (-v) (e p))).1) β r (o + realHex (-diagProj v)), _ at he
      generalize e p = q₀ at he hp
      subst q₀
      rw [hv] at he
      have hh := he (D p'.1)
      rw [translatedWindow_inverse] at hh
      exact hh.symm
  have hmap := sosPhysicalDiagonalMeasure_map_of_atom_translation β (-v) f g τ hτ hq
  change ((sosPhysicalDiagonalMeasure β f).map T).map s = (sosPhysicalDiagonalMeasure β g).map T
  rw [← hmap, Measure.map_map hs T.measurable, Measure.map_map T.measurable hτ]
  congr 1
  funext x
  exact (T.apply_symm_apply (s (T x))).symm

end
end TiltedIsing.Impl.Transfer
end
