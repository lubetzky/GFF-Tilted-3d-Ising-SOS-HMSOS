-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiProof
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangePalmCentering

import Mathlib.Tactic

/-! # Sitewise integrability of the Palm reference height

The finite-dimensional common-lift transfer centers the physical height by its Bochner mean at
every lattice site, so it needs that the Palm reference height is integrable at every site.
This is the integrability half of the reroot argument behind
`coordinateChangePalmReferenceHeight_sitewiseMeanProfile`
(§6.1 [`sec:quantitative-coordinate-change`]): the root slope is integrable by the mass transport
principle, the reroot action is measure preserving and shifts the height by the cocycle
`physicalPalmReferenceHeight_reroot_cocycle`, hence every unit increment is integrable, and the
height at a site is a finite sum of unit increments.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge

noncomputable section

private theorem hmsosPalmLatticeField_integrable_of_steps
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → HexCoord → ℝ)
    (hzero : Integrable (fun x => F x (0, 0)) μ)
    (heast : ∀ z, Integrable (fun x => F x (z + (1, 0)) - F x z) μ)
    (hnorth : ∀ z, Integrable (fun x => F x (z + (0, 1)) - F x z) μ)
    (z : HexCoord) : Integrable (fun x => F x z) μ := by
  have hrow (n : ℤ) : Integrable (fun x => F x (n, 0)) μ := by
    induction n using Int.induction_on with
    | zero => simpa using hzero
    | succ n hn =>
        have hstep := heast (n, 0)
        have hfun : (fun x => F x (n + 1, 0)) =
            fun x => F x (n, 0) + (F x (n + 1, 0) - F x (n, 0)) := by
          funext x
          ring
        rw [hfun]
        exact hn.add hstep
    | pred n hn =>
        have hstep := heast (-n - 1, 0)
        have hstep' : Integrable (fun x => F x (-n, 0) - F x (-n - 1, 0)) μ := by
          simpa using hstep
        have hfun : (fun x => F x (-n - 1, 0)) =
            fun x => F x (-n, 0) - (F x (-n, 0) - F x (-n - 1, 0)) := by
          funext x
          ring
        rw [hfun]
        exact hn.sub hstep'
  rcases z with ⟨z₁, z₂⟩
  have hcolumn (n : ℤ) : Integrable (fun x => F x (z₁, n)) μ := by
    induction n using Int.induction_on with
    | zero => simpa using hrow z₁
    | succ n hn =>
        have hstep := hnorth (z₁, n)
        have hstep' : Integrable (fun x => F x (z₁, n + 1) - F x (z₁, n)) μ := by
          simpa using hstep
        have hfun : (fun x => F x (z₁, n + 1)) =
            fun x => F x (z₁, n) + (F x (z₁, n + 1) - F x (z₁, n)) := by
          funext x
          ring
        rw [hfun]
        exact hn.add hstep'
    | pred n hn =>
        have hstep := hnorth (z₁, -n - 1)
        have hstep' : Integrable (fun x => F x (z₁, -n) - F x (z₁, -n - 1)) μ := by
          simpa using hstep
        have hfun : (fun x => F x (z₁, -n - 1)) =
            fun x => F x (z₁, -n) - (F x (z₁, -n) - F x (z₁, -n - 1)) := by
          funext x
          ring
        rw [hfun]
        exact hn.sub hstep'
  exact hcolumn z₂

/-- The root unit increment of the Palm reference height is integrable for the unnormalized
Palm restriction on the rooted-matching subtype. -/
private theorem hmsosPalmSubtype_rootStep_integrable
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) :
    Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val (physicalSlopeBaseStep i) : ℝ) -
        (physicalPalmReferenceHeight x.val (0, 0) : ℝ))
      (coordinateChangePalmSubtypeMeasure L) := by
  have h := (hmsosPalmReference_mean_slopes L i).1
  rw [← coordinateChangePalmReferenceHeightMeasure_eq_hmsosTransferPalmMap,
    coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap] at h
  have hm : Measurable (fun φ : HexCoord → ℤ =>
      ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)) := by fun_prop
  have hfield : Measurable (fun x : CoordinateChangePalmMatching =>
      coordinateChangePalmReferenceHeightField x.val) :=
    coordinateChangePalmReferenceHeightField_measurable.comp measurable_subtype_coe
  have h' := ((integrable_map_measure hm.aestronglyMeasurable
    hfield.aemeasurable).mp h)
  have hcongr : Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val (physicalSlopeBaseStep i) : ℝ) -
        (physicalPalmReferenceHeight x.val (0, 0) : ℝ))
      (coordinateChangePalmNormalizedSubtypeMeasure L) := by
    refine h'.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply]
    rw [coordinateChangePalmReferenceHeightField_eq_reference x.val x.property]
    push_cast
    rfl
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hc0 : ENNReal.ofReal (lozengeOrientationDensity L 2) ≠ 0 := by
    simpa using hρ
  have hscale : coordinateChangePalmSubtypeMeasure L =
      ENNReal.ofReal (lozengeOrientationDensity L 2) •
        coordinateChangePalmNormalizedSubtypeMeasure L := by
    rw [coordinateChangePalmNormalizedSubtypeMeasure, smul_smul,
      ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_smul]
  rw [hscale]
  exact hcongr.smul_measure ENNReal.ofReal_ne_top

private theorem hmsosPalmSubtype_unitStep_integrable
    (L : StationaryErgodicLozengeLaw) (i : Fin 2) (v : HexCoord) :
    Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val (v + physicalSlopeBaseStep i) : ℝ) -
        (physicalPalmReferenceHeight x.val v : ℝ))
      (coordinateChangePalmSubtypeMeasure L) := by
  have hroot := hmsosPalmSubtype_rootStep_integrable L i
  have hcomp : Integrable
      ((fun x : CoordinateChangePalmMatching =>
        (physicalPalmReferenceHeight x.val (physicalSlopeBaseStep i) : ℝ) -
          (physicalPalmReferenceHeight x.val (0, 0) : ℝ)) ∘ physicalPalmRerootAction v)
      (coordinateChangePalmSubtypeMeasure L) :=
    (coordinateChangePalmReroot_measurePreserving L v).integrable_comp_emb
      (physicalPalmRerootAction v).measurableEmbedding |>.mpr hroot
  refine hcomp.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, physicalPalmRerootAction_apply_val]
  rw [physicalPalmReferenceHeight_reroot_cocycle x.val v
    (physicalSlopeBaseStep i) x.property]
  rw [physicalPalmReferenceHeight_reroot_cocycle x.val v (0, 0) x.property]
  have hcomm : physicalSlopeBaseStep i + v = v + physicalSlopeBaseStep i := by
    ext <;> simp [add_comm]
  rw [hcomm]
  have hzero : (0, 0) + v = v := by ext <;> simp
  rw [hzero]
  push_cast
  ring

/-- The Palm reference height is integrable at every lattice site under the actual Palm law
of the reference height. -/
theorem hmsosPalmReferenceHeight_integrable
    (L : StationaryErgodicLozengeLaw) (z : ℤ × ℤ) :
    Integrable (fun h : ℤ × ℤ → ℤ => (h z : ℝ))
      ((hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight) := by
  let μ := coordinateChangePalmSubtypeMeasure L
  have hzero : Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val (0, 0) : ℝ)) μ := by
    have hfun : (fun x : CoordinateChangePalmMatching =>
        (physicalPalmReferenceHeight x.val (0, 0) : ℝ)) = fun _ => 0 := by
      funext x
      exact_mod_cast physicalPalmReferenceHeight_zero x.val x.property.1 x.property.2
    rw [hfun]
    exact integrable_zero _ _ _
  have heast (w : HexCoord) : Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val (w + (1, 0)) : ℝ) -
        (physicalPalmReferenceHeight x.val w : ℝ)) μ := by
    have h := hmsosPalmSubtype_unitStep_integrable L 0 w
    simpa [physicalSlopeBaseStep_zero, μ] using h
  have hnorth (w : HexCoord) : Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val (w + (0, 1)) : ℝ) -
        (physicalPalmReferenceHeight x.val w : ℝ)) μ := by
    have h := hmsosPalmSubtype_unitStep_integrable L 1 w
    simpa [physicalSlopeBaseStep_one, μ] using h
  have hsub := hmsosPalmLatticeField_integrable_of_steps μ
    (fun x w => (physicalPalmReferenceHeight x.val w : ℝ)) hzero heast hnorth z
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  have hnorm : Integrable (fun x : CoordinateChangePalmMatching =>
      (physicalPalmReferenceHeight x.val z : ℝ))
      (coordinateChangePalmNormalizedSubtypeMeasure L) := by
    rw [coordinateChangePalmNormalizedSubtypeMeasure]
    exact hsub.smul_measure (ENNReal.inv_ne_top.mpr (by simpa using hρ))
  rw [← coordinateChangePalmReferenceHeightMeasure_eq_hmsosTransferPalmMap,
    coordinateChangePalmReferenceHeightMeasure_eq_subtypeMap]
  have hψ : Measurable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) :=
    (measurable_of_countable fun n : ℤ => (n : ℝ)).comp (measurable_pi_apply z)
  have hfield : Measurable (fun x : CoordinateChangePalmMatching =>
      coordinateChangePalmReferenceHeightField x.val) :=
    coordinateChangePalmReferenceHeightField_measurable.comp measurable_subtype_coe
  refine (integrable_map_measure hψ.aestronglyMeasurable hfield.aemeasurable).mpr ?_
  refine hnorm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [coordinateChangePalmReferenceHeightField_eq_reference x.val x.property]

/-! ### Statement

`hmsosPalmReferenceHeight_integrable L z` : for the stationary ergodic lozenge law `L` and every
lattice site `z`, the coordinate `h ↦ h z` is integrable under the Palm law
`(hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight` of the physical reference height
(§6.1 [`sec:quantitative-coordinate-change`]; proof pattern of
`coordinateChangePalmReferenceHeight_sitewiseMeanProfile`). It is a helper for the centering of
`TiltedIsing.testPairing`; it is not itself a source node. -/

end
end TiltedIsing.Impl.Transfer

end
