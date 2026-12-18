-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryLaw
public import TiltedIsing.Impl.Transfer.SosPhysicalRestrictedHistoryLaw
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgReferenceMarginal
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitFiniteDecoder

/-! # Conditioning the actual complete-history law on its SOS reference

The normalized full overlap gas
at a fixed reference has exactly the conditional physical Boltzmann
mass of the complete two-stage histories.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- The raw reference field of a complete SOS history atom is the
field of its physical matching, independently of the decoration. -/
theorem sosHistoryEdgeField {n a b : ℕ+} {D : Type*}
    (observe : PhysicalSosDiagonalOrbit n a b → D)
    (p : SosPhysicalDiagonalHistory n a b) :
    (sosPhysicalDiagonalObservation observe (sosPhysicalDiagonalHistoryEquiv n a b p)).1 =
      hmsosPhysicalReferenceEdgeField p.1 := by
  let S := (sosPhysicalMatchingFiberOfHistory p.1 p.2).val
  let q := sosPhysicalDiagonalHistoryEquiv n a b p
  have hq : q = Quotient.mk _ S := rfl
  obtain ⟨k,hk⟩ := Quotient.exact ((Quotient.out_eq q).trans hq).symm
  have he : q.out.val = physicalHmsosTranslate (k,k,k) S.val := by
    exact congrArg Subtype.val hk
  have hr : physicalSosFinalHeight q.out.val =
      physicalHmsosTranslate (k,k,k) (physicalSosFinalHeight S.val) := by
    rw [he, physicalSosFinal_translate S]
  have hs : occupiedCubeConfiguration (physicalSosFinalHeight q.out.val) =
      sosLocalitySpinShift (-k,-k,-k) (occupiedCubeConfiguration (physicalSosFinalHeight S.val)) := by
    rw [hr]
    funext c
    simp only [occupiedCubeConfiguration, physicalHmsosTranslate, sosLocalitySpinShift, Prod.add_def]
    apply Bool.decide_congr
    simp only [sub_eq_add_neg]
    omega
  have hS : physicalSosFinalHeight S.val = diagonalTilingVolumeLift n a b p.1.val p.1.property :=
    (sosPhysicalMatchingFiberOfHistory p.1 p.2).property
  let H := diagonalTilingVolumeLift n a b p.1.val p.1.property
  let hH := (diagonalTilingVolumeLift_rootingT1 n a b p.1.val p.1.property).1
  have hM : rootingT1TorusTiling n a b H hH = p.1.val :=
    (rooting_volume_charge_and_bijection n a b).2.2.1 p.1.val p.1.property |>.2.2
  funext e
  change decide (e ∈ surfacePlaquetteImage (occupiedCubeConfiguration (physicalSosFinalHeight q.out.val))) =
    decide (e ∈ surfacePlaquetteImage
      (matchingSurface (hmsosMatchingForgetPeriods (physicalMatchingEquiv n a b p.1.val))))
  rw [hs, sosLocalitySpinShift_surfaceImage_diagonal, hS,
    ← diagonalTilingVolumeLift_t1_fixed n a b p.1.val p.1.property,
    hmsosMatchingForgetPeriods_surface]
  have heq := congrArg (fun T => surfacePlaquetteImage
    (matchingSurface (physicalMatchingEquiv n a b T))) hM
  rw [physicalMatchingEquiv_rootingT1TorusTiling, rootingT1PeriodicMatching_surfaceImage] at heq
  exact Bool.decide_congr (Set.ext_iff.mp heq e)

/-- Positive mass at each fixed reference, before or after normalizing its
complete fiber, comes from the empty history in that same fiber. -/
theorem sosCompleteHistoryPartition_ne_zero {n a b : ℕ+}
    (β : ℝ) (M : RootingVolumeTorusTiling n a b) :
    (∑' h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M), ENNReal.ofReal (Real.exp (-β * h.excess))) ≠ 0 := by
  let h := sosExpansionEmptyHistory (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
  intro he
  exact ((ENNReal.ofReal_pos.mpr (Real.exp_pos (-β * h.excess))).ne')
    (ENNReal.tsum_eq_zero.mp he h)

/-- Every physical matching fiber, including the wrapping histories, has
the exact full-gas conditional law. Conditioning the tiling on a
horizontal face can therefore keep the same complete-history fiber. -/
theorem sosPhysicalDiagonalMeasure_referenceFiber {n a b : ℕ+} {D : Type*}
    [MeasurableSpace D] (β : ℝ) (B : SosEnlargedCoefficientScales n a b β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → D)
    (M : RootingVolumeTorusTiling n a b) (E : Set D) (hE : MeasurableSet E) :
    let e := sosPhysicalDiagonalHistoryEquiv n a b
    let w (h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) := ENNReal.ofReal (Real.exp (-β * h.excess))
    sosPhysicalDiagonalMeasure β (decorate ∘ e.symm) ({hmsosPhysicalReferenceEdgeField M} ×ˢ E) =
      ((ENNReal.ofReal (physicalSosDiagonalPartition β n a b))⁻¹ * (∑' h, w h)) *
        (((sosCompleteHistoryPMF B (sosPhysicalImageReference M)
          (sosPhysicalImageReference_monotone M) hβ).map (fun h => decorate ⟨M,h⟩)).toMeasure E) := by
  dsimp only
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let Z := ENNReal.ofReal (physicalSosDiagonalPartition β n a b)
  let X := {hmsosPhysicalReferenceEdgeField M} ×ˢ E
  have hX : MeasurableSet X := (measurableSet_singleton _).prod hE
  let w (h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) := ENNReal.ofReal (Real.exp (-β * h.excess))
  let T := ∑' h, w h
  let P := sosCompleteHistoryPMF B (sosPhysicalImageReference M)
    (sosPhysicalImageReference_monotone M) hβ
  have hT₀ : T ≠ 0 := sosCompleteHistoryPartition_ne_zero β M
  have hTtop : T ≠ ⊤ := by
    dsimp [T, w]
    rw [← sosOverlapGas_partition_eq B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)]
    exact (sosOverlapFullLaw B (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) hβ).partition_ne_top
  have hsum : sosPhysicalDiagonalMeasure β (decorate ∘ e.symm) X =
      Z⁻¹ * ∑' h, w h * E.indicator 1 (decorate ⟨M,h⟩) := by
    unfold sosPhysicalDiagonalMeasure
    rw [← Measure.sum_comp_equiv e, Measure.smul_apply, Measure.sum_apply _ hX]
    simp only [Function.comp_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_sigma']
    congr 1
    rw [tsum_eq_single M]
    · apply tsum_congr
      intro h
      rw [Measure.dirac_apply' _ hX]
      let p : SosPhysicalDiagonalHistory n a b := ⟨M,h⟩
      have hp : sosPhysicalDiagonalObservation (decorate ∘ e.symm) (e p) ∈ X ↔ decorate p ∈ E := by
        change (sosPhysicalDiagonalObservation (decorate ∘ e.symm) (e p)).1 ∈
          {hmsosPhysicalReferenceEdgeField M} ∧
            decorate (e.symm (e p)) ∈ E ↔ decorate p ∈ E
        rw [e.symm_apply_apply, sosHistoryEdgeField]
        simp [p]
      by_cases ht : decorate p ∈ E
      · rw [Set.indicator_of_mem (hp.mpr ht), Set.indicator_of_mem ht]
        rw [show physicalSosDiagonalWeight β (e p) = Real.exp (-β * h.excess) from
          sosPhysicalDiagonalHistoryEquiv_weight β p]
        rfl
      · rw [Set.indicator_of_notMem (fun he => ht (hp.mp he)), Set.indicator_of_notMem ht]
        simp
    · intro N hN
      apply ENNReal.tsum_eq_zero.mpr
      intro h
      rw [Measure.dirac_apply' _ hX]
      have hn : sosPhysicalDiagonalObservation (decorate ∘ e.symm) (e ⟨N,h⟩) ∉ X := by
        intro hx
        have hh := Set.mem_singleton_iff.mp hx.1
        rw [sosHistoryEdgeField] at hh
        exact hN (hmsosPhysicalReferenceEdgeField_injective hh)
      rw [Set.indicator_of_notMem hn, mul_zero]
  rw [hsum]
  change _ = (Z⁻¹ * T) * (P.map (fun h => decorate ⟨M,h⟩)).toMeasure E
  let : MeasurableSpace (twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) := ⊤
  let f (h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) := decorate ⟨M,h⟩
  have hf : Measurable f := fun _ _ => trivial
  change _ = (Z⁻¹ * T) * (P.map f).toMeasure E
  rw [← PMF.toMeasure_map _ _ hf, Measure.map_apply hf hE,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (hf hE), PMF.toOuterMeasure_apply]
  have hp (h : twoStepHistory n a b (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M)) :
      (f ⁻¹' E).indicator P h = (w h * E.indicator 1 (f h)) * T⁻¹ := by
    by_cases hm : f h ∈ E
    · rw [Set.indicator_of_mem (show h ∈ f ⁻¹' E from hm), Set.indicator_of_mem hm]
      simp only [Pi.one_apply, mul_one]
      exact sosCompleteHistoryPMF_apply B _ _ hβ h
    · rw [Set.indicator_of_notMem (show h ∉ f ⁻¹' E from hm), Set.indicator_of_notMem hm]
      simp
  simp_rw [hp, ENNReal.tsum_mul_right]
  rw [show (Z⁻¹ * T) * ((∑' h, w h * E.indicator 1 (f h)) * T⁻¹) =
      Z⁻¹ * (T * T⁻¹) * (∑' h, w h * E.indicator 1 (f h)) by ac_rfl,
    ENNReal.mul_inv_cancel hT₀ hTtop, mul_one]

/-- On a retained reference atom, horizontal-face conditioning only rescales
the reference mass. Its exact full-history conditional is still the full
overlap gas on both sorting stages. -/
theorem sosPhysicalConditionedDiagonalMeasure_referenceFiber {n a b : ℕ+} {D : Type*}
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] [Nonempty D]
    (β : ℝ) (hβpos : 0 < β) (B : SosEnlargedCoefficientScales n a b β)
    (hβ : sosKernelTemperatureThreshold ≤ β)
    (decorate : SosPhysicalDiagonalHistory n a b → D)
    (M : RootingVolumeTorusTiling n a b)
    (hM : hmsosPhysicalReferenceEdgeField M (blackVertex 0, whiteVertex 0) = true)
    (E : Set D) (hE : MeasurableSet E) :
    let observe := decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm
    let P := (conditionProbabilityMeasure (sosPhysicalDiagonalLaw β hβpos observe)
        (physicalPalmCylinder D) : Measure (PhysicalPalmDiagonalData D))
    let W := (((sosCompleteHistoryPMF B (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) hβ).map (fun h => decorate ⟨M,h⟩)).toMeasure E)
    P ({hmsosPhysicalReferenceEdgeField M} ×ˢ E) =
      P ({hmsosPhysicalReferenceEdgeField M} ×ˢ (Set.univ : Set D)) * W := by
  dsimp only
  let observe := decorate ∘ (sosPhysicalDiagonalHistoryEquiv n a b).symm
  let μ := sosPhysicalDiagonalLaw β hβpos observe
  let A := physicalPalmCylinder D
  let P := conditionProbabilityMeasure μ A
  have hm : (μ : Measure _) A = ENNReal.ofReal (physicalSosPalmProbability β n a b) :=
    sosPhysicalDiagonalMeasure_palm_mass β hβpos observe
  have hA : 0 < μ A := by
    apply ENNReal.coe_pos.mp
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hm]
    exact ENNReal.ofReal_pos.mpr (physicalSosPalm_probability β hβpos n a b).2
  have hn : μ.toFiniteMeasure.restrict A ≠ 0 := by
    rw [FiniteMeasure.restrict_nonzero_iff]
    exact hA.ne'
  have hP : (P : Measure _) =
      ((↑(μ.toFiniteMeasure.restrict A).mass⁻¹ : ENNReal)) • (μ : Measure _).restrict A :=
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hn
  have he (S : Set D) (hS : MeasurableSet S) :
      (P : Measure _) ({hmsosPhysicalReferenceEdgeField M} ×ˢ S) =
      ((↑(μ.toFiniteMeasure.restrict A).mass⁻¹ : ENNReal)) *
        (μ : Measure _) ({hmsosPhysicalReferenceEdgeField M} ×ˢ S) := by
    have hs : {hmsosPhysicalReferenceEdgeField M} ×ˢ S ⊆ A := by
      intro p hp
      have hx : p.1 = hmsosPhysicalReferenceEdgeField M := Set.mem_singleton_iff.mp hp.1
      change p.1 (blackVertex 0, whiteVertex 0) = true
      rw [hx, hM]
    rw [hP, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply
      ((measurableSet_singleton _).prod hS), Set.inter_eq_left.mpr hs]
  change (P : Measure (PhysicalPalmDiagonalData D)) ({hmsosPhysicalReferenceEdgeField M} ×ˢ E) =
    (P : Measure (PhysicalPalmDiagonalData D))
      ({hmsosPhysicalReferenceEdgeField M} ×ˢ (Set.univ : Set D)) * _
  rw [he E hE, he Set.univ MeasurableSet.univ]
  change _ * sosPhysicalDiagonalMeasure β observe _ =
    (_ * sosPhysicalDiagonalMeasure β observe _) * _
  rw [sosPhysicalDiagonalMeasure_referenceFiber β B hβ decorate M E hE,
    sosPhysicalDiagonalMeasure_referenceFiber β B hβ decorate M Set.univ MeasurableSet.univ,
    measure_univ, mul_one]
  ac_rfl

end
end TiltedIsing.Impl.Transfer
end
