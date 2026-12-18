-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointMarginal
public import TiltedIsing.Impl.Transfer.PhysicalDiagonalStationarity

/-! # The physical reference law on tiling classes

The annealed locality law (Proposition 6.16 [`prop:hmsos-conditional-locality`]) uses the tiling class of
the actual physical reference, forgetting its common height lift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

private theorem reference_ext {n a b : ℕ+} {φ ψ : PeriodicFootprintReference n a b}
    (h : φ.spin = ψ.spin) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- Forget the common height lift of the sorted reference of a physical atom. -/
def hmsosPhysicalOrbitTilingClass {n a b : ℕ+} :
    PhysicalHmsosDiagonalOrbit n a b → HmsosPeriodicTilingClass n a b :=
  Quotient.lift (fun H => Quotient.mk _ (physicalHmsosReferenceOfHeight H)) (by
    intro H K h
    obtain ⟨k, hk⟩ := h
    have hclass : H.val ∈ physicalHmsosHeights n a b :=
      physicalHmsosRootingClass_eq_periods n a b ▸ H.property
    have hr := ((physicalHmsos_class_identification n a b H.val).2 (k,k,k) hclass).2
    apply Quotient.sound
    refine ⟨-k, reference_ext ?_⟩
    change (fun c => rootingT1Config H.val (c + (-k,-k,-k))) = rootingT1Config K.val
    change rootingT1Config (physicalHmsosTranslate (k,k,k) H.val) = _ at hr
    rw [hk, hr]
    funext c
    simp [physicalHmsosCubeTranslate, sub_eq_add_neg]
    rfl)

/-- The tiling projection intertwines arbitrary spatial translations exactly on
the quotient, including translations that change the chosen height lift. -/
theorem hmsosPhysicalOrbitTilingClass_translate {n a b : ℕ+}
    (v : Cube) (q : PhysicalHmsosDiagonalOrbit n a b) :
    hmsosPhysicalOrbitTilingClass (physicalDiagonalTranslate (-(footprintSortCube v)) q) =
      hmsosPeriodicTilingTranslate v (hmsosPhysicalOrbitTilingClass q) := by
  induction q using Quotient.inductionOn with
  | h H =>
    let u := -(footprintSortCube v)
    let K : PhysicalHmsosHeightClass n a b :=
      ⟨physicalHmsosTranslate u H.val, physicalHmsosTranslate_mem n a b H.val H.property u⟩
    change (Quotient.mk (HmsosPeriodicTilingSetoid n a b) (physicalHmsosReferenceOfHeight K)) =
      Quotient.mk _ (periodicReferenceSortedShift (physicalHmsosReferenceOfHeight H) v)
    apply congrArg (Quotient.mk _)
    apply reference_ext
    have hclass : H.val ∈ physicalHmsosHeights n a b :=
      physicalHmsosRootingClass_eq_periods n a b ▸ H.property
    have hr := ((physicalHmsos_class_identification n a b H.val).2 u hclass).2
    change rootingT1Config (physicalHmsosTranslate u H.val) =
      (fun c => rootingT1Config H.val (c + footprintSortCube v))
    change rootingT1Config (physicalHmsosTranslate u H.val) = _ at hr
    rw [hr]
    funext c
    simp [physicalHmsosCubeTranslate, u, sub_eq_add_neg]
    rfl

/-- The exact sector law, with the canonical matching lifts projected to
tiling classes. -/
def hmsosPhysicalTilingClassMeasure (β : ℝ) (n a b : ℕ+) :
    Measure (HmsosPeriodicTilingClass n a b) :=
  Measure.sum fun M : RootingVolumeTorusTiling n a b =>
    ENNReal.ofReal (physicalHmsosSectorMass β M) •
      Measure.dirac (Quotient.mk _ (physicalHmsosMatchingReference M))

private theorem tilingClass_preimage {n a b : ℕ+} (p : RootingVolumeExactPreimageSum n a b) :
    hmsosPhysicalOrbitTilingClass ((rootingVolumeOrbitExactPreimageEquiv n a b).symm p) =
      Quotient.mk _ (physicalHmsosMatchingReference p.1) := by
  change Quotient.mk _ (physicalHmsosReferenceOfHeight p.2.1) = _
  congr 1
  apply reference_ext
  exact p.2.2

/-- The tiling-class marginal is obtained by forgetting the history of every
actual Gibbs atom. -/
theorem hmsosPhysicalTilingClassMeasure_eq_orbitSum (β : ℝ) (hβ : 0 < β) (n a b : ℕ+) :
    hmsosPhysicalTilingClassMeasure β n a b =
      (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n a b))⁻¹ •
        Measure.sum (fun q : PhysicalHmsosDiagonalOrbit n a b =>
          ENNReal.ofReal (physicalPalmJointWeight β q) •
            Measure.dirac (hmsosPhysicalOrbitTilingClass q)) := by
  let e := rootingVolumeOrbitExactPreimageEquiv n a b
  let Z := physicalHmsosDiagonalSectorPartition β n a b
  have hZ : 0 < Z := physicalHmsosDiagonalSectorPartition_pos β hβ n a b
  ext E hE
  rw [hmsosPhysicalTilingClassMeasure, Measure.smul_apply, Measure.sum_apply _ hE,
    Measure.sum_apply _ hE]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← e.symm.tsum_eq]
  have hterm (p : RootingVolumeExactPreimageSum n a b) :
      ENNReal.ofReal (physicalPalmJointWeight β (e.symm p)) *
          Measure.dirac (hmsosPhysicalOrbitTilingClass (e.symm p)) E =
        ENNReal.ofReal (physicalHmsosHeightClassWeight β n a b p.2.1) *
          Measure.dirac (Quotient.mk _ (physicalHmsosMatchingReference p.1)) E := by
    rw [tilingClass_preimage]
    rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_sigma', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro M
  let w (H : {H : PhysicalHmsosHeightClass n a b // H ∈ rootingT1Preimages n a b M}) :=
    physicalHmsosHeightClassWeight β n a b H.val
  have hw : Summable w := (physicalHmsos_strip_counting β hβ n a b).2.1.comp_injective
    (i := fun H => (⟨M, H⟩ : RootingVolumeExactPreimageSum n a b))
    (fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hnonneg (H : {H : PhysicalHmsosHeightClass n a b // H ∈ rootingT1Preimages n a b M}) :
      0 ≤ w H := (Real.exp_pos _).le
  change _ = (ENNReal.ofReal Z)⁻¹ *
    ∑' H, ENNReal.ofReal (w H) * Measure.dirac (Quotient.mk _ (physicalHmsosMatchingReference M)) E
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hw]
  change ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M / Z) * _ =
    (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) * _)
  rw [ENNReal.ofReal_div_of_pos hZ, div_eq_mul_inv]
  ac_rfl

/-- Translation preserves the physical tiling-class marginal in the
annealed locality clause. -/
theorem hmsosPhysicalTilingClassMeasure_shiftInvariant (β : ℝ) (hβ : 0 < β) (n a b : ℕ+) :
    HmsosPeriodicTilingShiftInvariant (hmsosPhysicalTilingClassMeasure β n a b) := by
  intro v E
  have hE : MeasurableSet E := trivial
  have hpre : MeasurableSet (hmsosPeriodicTilingTranslate v ⁻¹' E) := trivial
  rw [hmsosPhysicalTilingClassMeasure_eq_orbitSum β hβ, Measure.smul_apply, Measure.smul_apply,
    Measure.sum_apply _ hpre, Measure.sum_apply _ hE]
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  conv_rhs => rw [← (physicalDiagonalTranslateEquiv (n := n) (Θ₁ := a) (Θ₂ := b) (-(footprintSortCube v))).tsum_eq]
  apply tsum_congr
  intro q
  simp only [physicalDiagonalTranslateEquiv, Equiv.coe_fn_mk, physicalDiagonalTranslate_weight,
    hmsosPhysicalOrbitTilingClass_translate, Measure.dirac_apply' _ hE, Measure.dirac_apply' _ hpre]
  by_cases h : hmsosPeriodicTilingTranslate v (hmsosPhysicalOrbitTilingClass q) ∈ E <;>
    simp [Set.indicator, h]

local instance hmsosPhysicalTilingClassReferenceMeasurable (n a b : ℕ+) : MeasurableSpace (PeriodicFootprintReference n a b) := ⊤

/-- The class-valued law has the same sector masses as the law of canonical
height representatives. -/
theorem hmsosPhysicalFootprintReferenceMeasure_map_class (β : ℝ) (n a b : ℕ+) :
    (hmsosPhysicalFootprintReferenceMeasure β n a b).map
      (Quotient.mk (HmsosPeriodicTilingSetoid n a b)) =
    hmsosPhysicalTilingClassMeasure β n a b := by
  have hm : Measurable (Quotient.mk (HmsosPeriodicTilingSetoid n a b)) := by
    intro E hE
    trivial
  rw [hmsosPhysicalFootprintReferenceMeasure, Measure.map_sum hm.aemeasurable]
  simp only [hmsosPhysicalTilingClassMeasure, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]

/-- The class-valued reference marginal is a probability law. -/
theorem hmsosPhysicalTilingClassMeasure_probability (β : ℝ) (hβ : 0 < β) (n a b : ℕ+) :
    IsProbabilityMeasure (hmsosPhysicalTilingClassMeasure β n a b) := by
  rw [← hmsosPhysicalFootprintReferenceMeasure_map_class]
  let := hmsosPhysicalFootprintReferenceMeasure_probability β hβ n a b
  exact (Measure.isProbabilityMeasure_map_iff (by
    exact (show Measurable (Quotient.mk (HmsosPeriodicTilingSetoid n a b)) from
      fun _ _ => trivial).aemeasurable)).2 inferInstance

/-- Forgetting the common lift preserves every triangle witness probability and
therefore preserves the spatial average of those probabilities (Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosPhysicalTilingWitnessAlpha_eq (β : ℝ) (n a b : ℕ+)
    (hR : 2 ≤ historyRadius β) (s : ℝ) :
    hmsosTilingWitnessAlpha β hR (hmsosPhysicalTilingClassMeasure β n a b) s =
      hmsosWitnessAlpha β hR (hmsosPhysicalFootprintReferenceMeasure β n a b) s := by
  have hm : Measurable (Quotient.mk (HmsosPeriodicTilingSetoid n a b)) := fun _ _ => trivial
  rw [← hmsosPhysicalFootprintReferenceMeasure_map_class]
  unfold hmsosTilingWitnessAlpha hmsosWitnessAlpha
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Measure.map_apply hm (show
    MeasurableSet (hmsosTilingReconstructionWitnessEvent β hR x s) from trivial)]
  rfl

end
end TiltedIsing.Impl.Transfer
end
