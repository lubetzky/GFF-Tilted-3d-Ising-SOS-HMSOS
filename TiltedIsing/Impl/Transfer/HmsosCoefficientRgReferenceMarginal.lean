-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgSectorLaw
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferDiagonalStatement
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitOrientationDensities
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomPatchAgreement
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Unmarked Gibbs marginal on the volume-selected reference

§6.2.3 [`sec:hmsos-rooting`]. The projected matching of an entire
diagonal orbit is a function of the reference in its exact preimage.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section

private theorem physicalReferenceObservation_eq_at_preimage
    {n Θ₁ Θ₂ : ℕ+} (a : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
    physicalPalmDiagonalObservation (fun _ => PUnit.unit)
        ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm a) =
      hmsosDiagonalMatchingObservation
        (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ a.1.1)) := by
  let q := (rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm a
  let H := a.2.1
  have hH : H.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ H.2
  have hq : Quotient.mk (physicalHmsosDiagonalSetoid n Θ₁ Θ₂) q.out =
      Quotient.mk _ H := (Quotient.out_eq q).trans rfl
  obtain ⟨k, hk⟩ := Quotient.exact hq
  have hqphys : q.out.1 ∈ physicalHmsosHeights n Θ₁ Θ₂ :=
    physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ q.out.2
  have hshift := rootingT1TorusTiling_diagonalTranslate n Θ₁ Θ₂ q.out.1 hqphys k
  have hdiag : rootingT1TorusTiling n Θ₁ Θ₂ q.out.1 hqphys =
      rootingT1TorusTiling n Θ₁ Θ₂ H.1 hH := by
    have he : H.1 = physicalHmsosTranslate (k, k, k) q.out.1 := hk
    have h' := hshift.symm
    revert hH
    rw [he]
    intro hH
    exact h'
  let hL := (diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ a.1.1 a.1.2).1
  have hpre : rootingT1Config H.1 =
      rootingT1Config (diagonalTilingVolumeLift n Θ₁ Θ₂ a.1.1 a.1.2) := a.2.2
  have hM : rootingT1TorusTiling n Θ₁ Θ₂ q.out.1 hqphys = a.1.1 :=
    hdiag.trans ((rootingT1TorusTiling_eq_of_config_eq n Θ₁ Θ₂ _ _ hH hL hpre).trans
      ((rooting_volume_charge_and_bijection n Θ₁ Θ₂).2.2.1 a.1.1 a.1.2).2.2)
  apply Prod.ext
  · funext edge
    change decide (edge ∈ surfacePlaquetteImage (rootingT1Config q.out.1)) =
      decide (edge ∈ surfacePlaquetteImage
        (matchingSurface (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ a.1.1))))
    rw [hmsosMatchingForgetPeriods_surface, ← hM,
      physicalMatchingEquiv_rootingT1TorusTiling, rootingT1PeriodicMatching_surfaceImage]
  · rfl

/-- Regroup the actual decorated Gibbs law by reference and complete fiber.
The observation in each fiber retains the decoration of the original orbit, and
the reference edge field is the volume-selected matching's observation. -/
theorem hmsosPhysicalDecoratedLaw_eq_referenceFiberSum
    {Decoration : Type*} [MeasurableSpace (PhysicalPalmDiagonalData Decoration)]
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration) :
    physicalPalmDiagonalMeasure β observe =
      (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ •
        Measure.sum (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
          Measure.sum (fun H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
              H ∈ rootingT1Preimages n Θ₁ Θ₂ M} =>
            ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) •
              Measure.dirac
                ((hmsosDiagonalMatchingObservation
                    (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.1))).1,
                  observe ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm ⟨M,H⟩)))) := by
  let e := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
  ext E hE
  simp only [physicalPalmDiagonalMeasure, Measure.smul_apply, Measure.sum_apply _ hE]
  congr 1
  rw [← e.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro M
  apply tsum_congr
  intro H
  have hbase := congrArg (fun x : PhysicalPalmDiagonalData PUnit.{1} => x.1)
    (physicalReferenceObservation_eq_at_preimage (⟨M,H⟩ : RootingVolumeExactPreimageSum n Θ₁ Θ₂))
  have hobs : physicalPalmDiagonalObservation observe (e.symm ⟨M,H⟩) =
      ((hmsosDiagonalMatchingObservation
          (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.1))).1,
        observe (e.symm ⟨M,H⟩)) := Prod.ext hbase rfl
  rw [hobs]
  rfl

/-- The reference coordinates associated with a physical sector matching. -/
def hmsosPhysicalReferenceEdgeField {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : (HexVertex × HexVertex) → Bool :=
  (hmsosDiagonalMatchingObservation
    (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.1)) :
      PhysicalPalmDiagonalData PUnit.{1}).1

/-- A reference edge field identifies exactly one torus matching at the
specified windings. -/
theorem hmsosPhysicalReferenceEdgeField_injective {n Θ₁ Θ₂ : ℕ+} :
    Function.Injective (hmsosPhysicalReferenceEdgeField (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) := by
  intro M N he
  have hplane := hmsosRawMatchingObservation_injective he
  apply Subtype.ext
  apply (physicalMatchingEquiv n Θ₁ Θ₂).injective
  apply Subtype.ext
  exact congrArg (fun M : PlaneHoneycombMatching => M.val) hplane

/-- The exact mass of a reference atom paired with a decoration event.
Only the matching's complete physical fiber contributes to this mass. -/
theorem hmsosPhysicalDecoratedLaw_apply_referenceFiber
    {Decoration : Type*} [MeasurableSpace Decoration]
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (E : Set Decoration)
    (hE : MeasurableSet E) :
    physicalPalmDiagonalMeasure β observe ({hmsosPhysicalReferenceEdgeField M} ×ˢ E) =
      (ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂))⁻¹ *
        ∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
          ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) *
            E.indicator 1 (observe ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm ⟨M,H⟩)) := by
  let F : Set (PhysicalPalmDiagonalData Decoration) := {hmsosPhysicalReferenceEdgeField M} ×ˢ E
  have hF : MeasurableSet F := (measurableSet_singleton _).prod hE
  change physicalPalmDiagonalMeasure β observe F = _
  rw [hmsosPhysicalDecoratedLaw_eq_referenceFiberSum, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hF, tsum_eq_single M]
  · congr 1
    rw [Measure.sum_apply _ hF]
    apply tsum_congr
    intro H
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hF]
    let y := observe ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm ⟨M,H⟩)
    change _ * F.indicator 1 (hmsosPhysicalReferenceEdgeField M, y) = _ * E.indicator 1 y
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem (show (hmsosPhysicalReferenceEdgeField M, y) ∈ F from
        ⟨Set.mem_singleton _, hy⟩), Set.indicator_of_mem hy]
      simp only [Pi.one_apply]
    · rw [Set.indicator_of_notMem (show (hmsosPhysicalReferenceEdgeField M, y) ∉ F from
        fun h => hy h.2), Set.indicator_of_notMem hy]
  · intro N hN
    rw [Measure.sum_apply _ hF]
    apply ENNReal.tsum_eq_zero.mpr
    intro H
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hF]
    have hne := fun he => hN (hmsosPhysicalReferenceEdgeField_injective he)
    have hn : (hmsosPhysicalReferenceEdgeField N,
        observe ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm ⟨N,H⟩)) ∉ F :=
      fun h => hne (Set.mem_singleton_iff.mp h.1)
    change _ * F.indicator 1 (hmsosPhysicalReferenceEdgeField N, _) = 0
    simp [Set.indicator_of_notMem hn]

/-- At each reference atom the actual decorated Gibbs conditional is
the normalized complete physical fiber, with its same decoration map. -/
theorem hmsosPhysicalDecoratedLaw_condDistrib
    {Decoration : Type*} [MeasurableSpace Decoration] [StandardBorelSpace Decoration]
    [Nonempty Decoration] (β : ℝ) (hβ : 0 < β) {n Θ₁ Θ₂ : ℕ+}
    (observe : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → Decoration)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (E : Set Decoration)
    (hE : MeasurableSet E) :
    let μ := physicalPalmDiagonalMeasure β observe
    letI := physicalPalmDiagonalMeasure_probability β hβ observe
    condDistrib Prod.snd Prod.fst μ (hmsosPhysicalReferenceEdgeField M) E =
      (ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M))⁻¹ *
        ∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
          ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) *
            E.indicator 1 (observe ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂).symm ⟨M,H⟩)) := by
  dsimp only
  let μ := physicalPalmDiagonalMeasure β observe
  letI := physicalPalmDiagonalMeasure_probability β hβ observe
  let F := hmsosPhysicalReferenceEdgeField M
  let Z := ENNReal.ofReal (physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂)
  let D := ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M)
  let w (H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M}) :=
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1
  have hw : Summable w := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.1.comp_injective
    (i := fun H => (⟨M, H⟩ : RootingVolumeExactPreimageSum n Θ₁ Θ₂))
    (fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hpart : (∑' H, ENNReal.ofReal (w H)) = D := by
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun H => show 0 ≤ w H from (Real.exp_pos _).le) hw).symm
  have hden : μ.map Prod.fst {F} = Z⁻¹ * D := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton _)]
    have he : Prod.fst ⁻¹' ({F} : Set ((HexVertex × HexVertex) → Bool)) =
        ({F} ×ˢ (Set.univ : Set Decoration)) := by
      ext ω
      simp
    rw [he]
    rw [hmsosPhysicalDecoratedLaw_apply_referenceFiber β observe M Set.univ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact congrArg (Z⁻¹ * ·) hpart
  have hZ₀ : Z ≠ 0 := (ENNReal.ofReal_pos.mpr
    (physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂)).ne'
  have hZtop : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD₀ : D ≠ 0 := (ENNReal.ofReal_pos.mpr
    (physicalHmsosCompleteFiberPartition_pos β hβ M)).ne'
  have hden₀ : μ.map Prod.fst {F} ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr hZtop) hD₀
  change condDistrib Prod.snd Prod.fst μ F E = _
  rw [condDistrib_apply_of_ne_zero measurable_fst measurable_snd F hden₀,
    hden, show (fun a : PhysicalPalmDiagonalData Decoration => (a.1, a.2)) = id from rfl,
    Measure.map_id, hmsosPhysicalDecoratedLaw_apply_referenceFiber β observe M E hE]
  change (Z⁻¹ * D)⁻¹ * (Z⁻¹ * _) = D⁻¹ * _
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hZtop))
    (Or.inr hD₀), inv_inv]
  rw [show ∀ x : ℝ≥0∞, (Z * D⁻¹) * (Z⁻¹ * x) = D⁻¹ * (Z * Z⁻¹) * x from fun x => by ac_rfl,
    ENNReal.mul_inv_cancel hZ₀ hZtop, mul_one]

/-- The unmarked diagonal Gibbs observation is the pushforward of the
exact physical reference law with one complete-fiber mass per reference. -/
theorem hmsosPhysicalReferenceMarginal_eq
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (physicalPalmDiagonalLaw β hβ (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      (fun _ => PUnit.unit) : Measure (PhysicalPalmDiagonalData PUnit.{1})) =
      Measure.sum (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
        ENNReal.ofReal (physicalHmsosSectorMass β M) •
          Measure.dirac (hmsosDiagonalMatchingObservation
            (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.1)))) := by
  let e := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
  let G (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    hmsosDiagonalMatchingObservation
      (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.1))
  let Z := physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂
  ext E hE
  change (physicalPalmDiagonalMeasure β
    (fun _ : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ => PUnit.unit)) E = _
  rw [physicalPalmDiagonalMeasure, Measure.smul_apply, Measure.sum_apply _ hE,
    Measure.sum_apply _ hE]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [← e.symm.tsum_eq]
  have hterm (a : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
      ENNReal.ofReal (physicalPalmJointWeight β (e.symm a)) *
        Measure.dirac (physicalPalmDiagonalObservation (fun _ => PUnit.unit) (e.symm a)) E =
      ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ a.2.1) *
        Measure.dirac (G a.1) E := by
    rw [physicalReferenceObservation_eq_at_preimage]
    rfl
  simp_rw [hterm]
  rw [ENNReal.tsum_sigma']
  change (ENNReal.ofReal Z)⁻¹ *
      (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        ∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
          ENNReal.ofReal (physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) *
            Measure.dirac (G M) E) = _
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro M
  rw [ENNReal.tsum_mul_right]
  let w (H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M}) :=
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1
  have hs : Summable w := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.1.comp_injective
    (i := fun H => (⟨M, H⟩ : RootingVolumeExactPreimageSum n Θ₁ Θ₂))
    (fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  have hnonneg (H) : 0 ≤ w H := (Real.exp_pos _).le
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs]
  change (ENNReal.ofReal Z)⁻¹ * (ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M) *
    Measure.dirac (G M) E) =
      ENNReal.ofReal (physicalHmsosCompleteFiberPartition β M / Z) * Measure.dirac (G M) E
  rw [ENNReal.ofReal_div_of_pos (show 0 < Z from
    physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂), div_eq_mul_inv]
  ac_rfl

/-- The complete-fiber masses as a law of normalized plane matchings. -/
def hmsosPhysicalMatchingMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Measure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  Measure.sum (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
    ENNReal.ofReal (physicalHmsosSectorMass β M) •
      Measure.dirac (hmsosMatchingForgetPeriods (physicalMatchingEquiv n Θ₁ Θ₂ M.1)))

/-- Observation of the normalized reference law gives the actual unmarked
Gibbs law. -/
theorem hmsosPhysicalMatchingMeasure_map (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (hmsosPhysicalMatchingMeasure β n Θ₁ Θ₂).map
        (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1}) =
      (physicalPalmDiagonalLaw β hβ (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (fun _ => PUnit.unit) : Measure _) := by
  have hm := hmsosDiagonalMatchingObservation_continuous.measurable
  have hm' : Measurable (hmsosDiagonalMatchingObservation :
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → PhysicalPalmDiagonalData PUnit.{1}) := hm
  rw [hmsosPhysicalReferenceMarginal_eq, hmsosPhysicalMatchingMeasure, Measure.map_sum hm'.aemeasurable]
  simp only [Measure.map_smul _ hm'.aemeasurable, Measure.map_dirac' hm']

/-- The reference marginal inherits probability normalization from the
entire diagonal Gibbs law. -/
def hmsosPhysicalMatchingLaw (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    ProbabilityMeasure TiltedIsing.Impl.Dimers.PlaneHoneycombMatching :=
  ⟨hmsosPhysicalMatchingMeasure β n Θ₁ Θ₂, by
    constructor
    have hm : Measurable (hmsosDiagonalMatchingObservation :
      TiltedIsing.Impl.Dimers.PlaneHoneycombMatching → PhysicalPalmDiagonalData PUnit.{1}) :=
      hmsosDiagonalMatchingObservation_continuous.measurable
    have he := Measure.map_apply (μ := hmsosPhysicalMatchingMeasure β n Θ₁ Θ₂)
      hm (MeasurableSet.univ : MeasurableSet (Set.univ : Set (PhysicalPalmDiagonalData PUnit.{1})))
    rw [Set.preimage_univ] at he
    rw [← he, hmsosPhysicalMatchingMeasure_map β hβ n Θ₁ Θ₂]
    exact measure_univ⟩

end
end TiltedIsing.Impl.Transfer
end
