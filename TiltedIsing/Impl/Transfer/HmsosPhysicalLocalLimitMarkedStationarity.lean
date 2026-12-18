-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDiagonalAction
public import TiltedIsing.Impl.Transfer.PhysicalDiagonalStationarity
public import TiltedIsing.Impl.Probability.JointLimitCore
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomInversion
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern

/-! # Finite Gibbs stationarity on the common marked carrier -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

private theorem refImage_mk {n Θ₁ Θ₂ : ℕ+} (H : PhysicalHmsosHeightClass n Θ₁ Θ₂) :
    surfacePlaquetteImage (rootingT1Config (Quotient.mk
        (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) H).out.val) =
      surfacePlaquetteImage (rootingT1Config H.val) := by
  let q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ H
  obtain ⟨k, hk⟩ := Quotient.exact (Quotient.out_eq q).symm
  change q.out.val = physicalHmsosTranslate (k,k,k) H.val at hk
  change surfacePlaquetteImage (rootingT1Config q.out.val) = _
  have hH : H.val ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.property
  have hc : rootingT1Config (physicalHmsosTranslate (k,k,k) H.val) =
      physicalHmsosCubeTranslate (k,k,k) (rootingT1Config H.val) :=
    ((physicalHmsos_class_identification n Θ₁ Θ₂ H.val).2 (k,k,k) hH).2
  rw [hk, hc, physicalPalm_surfacePlaquetteImage_diagonalTranslate]

/-- The reference record of a translated complete HMSOS atom is the
geometric translate of its original matching record (§6.3.1 [`sec:hmsos-reconstruction`]).
The projection is unaffected by the common integer lift. -/
theorem hmsosDiagonalObservation_reference_translate {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (z : HexCoord) (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    (physicalPalmDiagonalObservation observe (physicalDiagonalTranslate (-z.1,-z.2,0) q)).1 =
      (hmsosCommonDiagonalTranslate z (physicalPalmDiagonalObservation observe q)).1 := by
  let H := q.out
  let v : Cube := (-z.1,-z.2,0)
  let K : PhysicalHmsosHeightClass n Θ₁ Θ₂ :=
    ⟨physicalHmsosTranslate v H.val, physicalHmsosTranslate_mem n Θ₁ Θ₂ H.val H.property v⟩
  have hK : (Quotient.mk _ K : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) =
      physicalDiagonalTranslate v q := by
    rw [← Quotient.out_eq q]
    rfl
  have hH : H.val ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.property
  have hφ : rootingT1Config K.val =
      latticeShiftSpin (z.1,z.2,0) (rootingT1Config H.val) := by
    change rootingT1Config (physicalHmsosTranslate v H.val) = _
    have hc : rootingT1Config (physicalHmsosTranslate v H.val) =
        physicalHmsosCubeTranslate v (rootingT1Config H.val) :=
      ((physicalHmsos_class_identification n Θ₁ Θ₂ H.val).2 v hH).2
    rw [hc]
    funext c
    change rootingT1Config H.val (c - v) = rootingT1Config H.val (c + (z.1,z.2,0))
    apply congrArg (rootingT1Config H.val)
    ext <;> simp [v, Prod.add_def, Prod.sub_def, sub_eq_add_neg]
  funext e
  change decide (e ∈ surfacePlaquetteImage (rootingT1Config (physicalDiagonalTranslate v q).out.val)) =
    decide (translatedEdge z e ∈ surfacePlaquetteImage (rootingT1Config H.val))
  rw [← hK, refImage_mk K, hφ]
  have he := latticeShiftReference_tiling (z.1,z.2,0)
    (hmsosPhysicalPlanarReference (physicalHmsosReferenceOfHeight H)) (translatedEdge z e)
  rw [show diagProj (z.1,z.2,0) = z by ext <;> simp [diagProj], translatedEdge_inverse] at he
  exact decide_eq_decide.mpr he

/-- For the actual complete Gibbs law the orbit weight permutation gives
stationarity once the mark readout intertwines the same translation.
The reference part is derived from the sorting covariance above. -/
theorem hmsosDiagonalMeasure_stationary_of_markCovariance {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (z : HexCoord)
    (hmarks : ∀ q,
      observe (physicalDiagonalTranslate (-z.1,-z.2,0) q) =
        (hmsosCommonDiagonalTranslate z (physicalPalmDiagonalObservation observe q)).2) :
    (physicalPalmDiagonalMeasure β observe).map (hmsosCommonDiagonalTranslate z) =
      physicalPalmDiagonalMeasure β observe := by
  let v : Cube := (-z.1,-z.2,0)
  have hobs (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
      hmsosCommonDiagonalTranslate z (physicalPalmDiagonalObservation observe q) =
        physicalPalmDiagonalObservation observe (physicalDiagonalTranslate v q) :=
    (Prod.ext (hmsosDiagonalObservation_reference_translate observe z q) (hmarks q)).symm
  have hm := hmsosCommonDiagonalTranslate_measurable z
  unfold physicalPalmDiagonalMeasure
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_sum hm.aemeasurable]
  simp only [Measure.map_smul _ hm.aemeasurable, Measure.map_dirac' hm, hobs]
  congr 1
  ext E hE
  simp only [Measure.sum_apply _ hE, Measure.smul_apply, smul_eq_mul]
  have he := (physicalDiagonalTranslateEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) v).tsum_eq
    (fun q => ENNReal.ofReal (physicalPalmJointWeight β q) *
      Measure.dirac (physicalPalmDiagonalObservation observe q) E)
  simpa only [physicalDiagonalTranslateEquiv, Equiv.coe_fn_mk, physicalDiagonalTranslate_weight]
    using he

/-- Record each window in every translated chart. The chart is a site
index, so the geometric action becomes the precomposition action of
`lem:joint-limit` (Lemma 6.7 [`lem:joint-limit`]). -/
def hmsosJointLimitSiteRecord (ω : HmsosCommonDiagonalData) :
    ((Finset HexVertex × HexCoord) → HmsosCommonMarkedList) ×
      ((HexVertex × HexVertex) → Bool) :=
  (fun i => (hmsosCommonDiagonalTranslate i.2 ω).2 i.1, ω.1)

theorem hmsosJointLimitSiteRecord_measurable : Measurable hmsosJointLimitSiteRecord := by
  apply Measurable.prodMk _ measurable_fst
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i.1).comp
    (measurable_snd.comp (hmsosCommonDiagonalTranslate_measurable i.2))

/-- The original full list field is the chart at the origin. -/
theorem hmsosJointLimitSiteRecord_injective : Function.Injective hmsosJointLimitSiteRecord := by
  intro ω η h
  apply Prod.ext (congrArg Prod.snd h)
  funext A
  have hA := congrFun (congrArg Prod.fst h) (A, 0)
  change (hmsosCommonDiagonalTranslate 0 ω).2 A = (hmsosCommonDiagonalTranslate 0 η).2 A at hA
  simpa only [hmsosCommonDiagonalTranslate_zero] using hA

/-- Translating full marks intertwines precomposition on the site
record, on both branches of every window label. -/
theorem hmsosJointLimitSiteRecord_translate (z : HexCoord) (ω : HmsosCommonDiagonalData) :
    hmsosJointLimitSiteRecord (hmsosCommonDiagonalTranslate z ω) =
      jointLimitReindex (fun i => (i.1, i.2 + z))
        (fun e => (translateHex z e.1, translateHex z e.2)) (hmsosJointLimitSiteRecord ω) := by
  apply Prod.ext
  · funext i
    change (hmsosCommonDiagonalTranslate i.2 (hmsosCommonDiagonalTranslate z ω)).2 i.1 =
      (hmsosCommonDiagonalTranslate (i.2 + z) ω).2 i.1
    rw [hmsosCommonDiagonalTranslate_add]
  · rfl

end
end TiltedIsing.Impl.Transfer
end
