-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGridDual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Exact integration over the centered reciprocal cells -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

local instance freeSectorAngularPeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The additive angular torus of the free dispersion. -/
abbrev FreeSectorAngularTorus := AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

/-- The angular Haar measure of total mass ((2\pi)^2). -/
def freeSectorAngularVolume : Measure FreeSectorAngularTorus :=
  (volume : Measure (AddCircle (2 * Real.pi))).prod volume

private abbrev squareMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare

/-- The angular torus as a pair of unit complex numbers. -/
def freeSectorAngularPoint (p : FreeSectorAngularTorus) : Circle × Circle :=
  (p.1.toCircle, p.2.toCircle)

private theorem freeSectorAngularPoint_add (p q : FreeSectorAngularTorus) :
    freeSectorAngularPoint (p + q) = freeSectorAngularPoint p * freeSectorAngularPoint q := by
  simp [freeSectorAngularPoint, AddCircle.toCircle_add]

private theorem freeSectorAngularPoint_sub (p q : FreeSectorAngularTorus) :
    freeSectorAngularPoint (p - q) = freeSectorAngularPoint p / freeSectorAngularPoint q := by
  simp [freeSectorAngularPoint, sub_eq_add_neg, div_eq_mul_inv, AddCircle.toCircle_add,
    AddCircle.toCircle_neg]

private theorem freeSectorAngularPoint_injective : Function.Injective freeSectorAngularPoint := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  exact Prod.ext (AddCircle.injective_toCircle (by positivity : 2 * Real.pi ≠ 0) hx)
    (AddCircle.injective_toCircle (by positivity : 2 * Real.pi ≠ 0) hy)

private def freeSectorAngularLift (k : ℝ × ℝ) : FreeSectorAngularTorus := (k.1, k.2)

private theorem freeSectorAngularPoint_lift (k : ℝ × ℝ) :
    freeSectorAngularPoint (freeSectorAngularLift k) = freeSectorMomentumPoint k := by
  simp [freeSectorAngularPoint, freeSectorAngularLift, freeSectorMomentumPoint,
    AddCircle.toCircle_apply_mk]

private theorem freeSectorAngularPoint_surjective : Function.Surjective freeSectorAngularPoint := by
  intro z
  exact ⟨freeSectorAngularLift (freeSectorPrincipalAngles z),
    (freeSectorAngularPoint_lift _).trans (freeSectorMomentumPoint_principalAngles z)⟩

private theorem freeSectorAngularLift_preserves :
    MeasurePreserving freeSectorAngularLift squareMeasure freeSectorAngularVolume := by
  have h := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  change MeasurePreserving _ ((volume.prod volume).restrict
    (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi)) (volume.prod volume)
  rw [← Measure.prod_restrict]
  exact h.prod h

private def freeSectorAngularPeriod (T : RGTorusShape) :
    FreeSectorAngularTorus →+ FreeSectorAngularTorus where
  toFun p := (T.basis.a • p.1 - T.basis.c • p.2, T.basis.b • p.1 - T.basis.d • p.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, zsmul_add] <;> abel

private theorem freeSectorAngularPoint_period (T : RGTorusShape) (p : FreeSectorAngularTorus) :
    freeSectorAngularPoint (freeSectorAngularPeriod T p) =
      freeSectorPeriodHom T (freeSectorAngularPoint p) := by
  change ((T.basis.a • p.1 - T.basis.c • p.2).toCircle,
    (T.basis.b • p.1 - T.basis.d • p.2).toCircle) = _
  rw [freeSectorPeriodHom_apply]
  simp [freeSectorPeriodCharacter, freeSectorAngularPoint, sub_eq_add_neg,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, AddCircle.toCircle_zsmul, zpow_neg]

private theorem freeSectorAngularPeriod_preserves (T : RGTorusShape) :
    MeasurePreserving (freeSectorAngularPeriod T) freeSectorAngularVolume freeSectorAngularVolume := by
  let freeSectorAngularVolumeHaar : freeSectorAngularVolume.IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (AddCircle (2 * Real.pi))).prod volume).IsAddHaarMeasure
  apply AddMonoidHom.measurePreserving _ _ rfl
  · change Continuous fun (p : FreeSectorAngularTorus) =>
      (T.basis.a • p.1 - T.basis.c • p.2, T.basis.b • p.1 - T.basis.d • p.2)
    fun_prop
  · intro p
    let θ := freeSectorAngularPoint p
    let z := freeSectorReciprocalCellCenter T θ 1
    obtain ⟨q, hq⟩ := freeSectorAngularPoint_surjective z
    refine ⟨q, freeSectorAngularPoint_injective ?_⟩
    rw [freeSectorAngularPoint_period, hq, freeSectorPeriodHom_apply]
    exact mem_freeSectorCharacterGrid.mp (freeSectorReciprocalCellCenter_mem T θ 1)

private theorem freeSectorAngularSquareAngles (u : ℝ × ℝ) (hu : u ∈ freeSectorPrincipalSquare) :
    freeSectorPrincipalAngles (freeSectorAngularPoint (freeSectorAngularLift u)) = u := by
  rw [freeSectorAngularPoint_lift, freeSectorPrincipalAngles_momentumPoint hu]

private theorem freeSectorAngularPoint_continuous : Continuous freeSectorAngularPoint :=
  (AddCircle.continuous_toCircle.comp continuous_fst).prodMk
    (AddCircle.continuous_toCircle.comp continuous_snd)

private theorem freeSectorPrincipalAngles_measurable : Measurable freeSectorPrincipalAngles := by
  exact (Complex.measurable_arg.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
    (Complex.measurable_arg.comp (measurable_subtype_coe.comp measurable_snd))

private theorem freeSectorReciprocalCellPoint_continuous (T : RGTorusShape) (z : Circle × Circle) :
    Continuous (freeSectorReciprocalCellPoint T z) := by
  have hs : Continuous (freeSectorReciprocalShift T) := by
    change Continuous fun u : ℝ × ℝ =>
      (T.basis.i₁₁ * u.1 + T.basis.i₂₁ * u.2, -(T.basis.i₁₂ * u.1 + T.basis.i₂₂ * u.2))
    fun_prop
  have he : Continuous freeSectorMomentumPoint :=
    (Circle.exp.continuous.comp continuous_fst).prodMk (Circle.exp.continuous.comp continuous_snd)
  exact continuous_const.mul (he.comp hs)

private theorem freeSectorAngularCell_reindex (T : RGTorusShape)
    (θ : FreeSectorAngularTorus) (p : FreeSectorAngularTorus) (f : Circle × Circle → ℝ) :
    (∑ z : ↥(freeSectorCharacterGrid T 1), f (z.1 * freeSectorAngularPoint p)) =
      ∑ z : ↥(freeSectorCharacterGrid T (freeSectorAngularPoint θ)),
        f (freeSectorReciprocalCellPoint T z.1
          (freeSectorPrincipalAngles (freeSectorAngularPoint (freeSectorAngularPeriod T p - θ)))) := by
  let q := freeSectorAngularPoint p
  let θ' := freeSectorAngularPoint θ
  let c : ↥(freeSectorCharacterGrid T θ') :=
    ⟨freeSectorReciprocalCellCenter T θ' q, freeSectorReciprocalCellCenter_mem T θ' q⟩
  apply Fintype.sum_equiv (freeSectorCharacterGridTranslate T c)
  intro z
  have h := freeSectorReciprocalCellPoint_center_offset T θ' q
  rw [freeSectorAngularPoint_sub, freeSectorAngularPoint_period]
  change f (z.1 * q) = f (freeSectorReciprocalCellPoint T (z.1 * c.1)
    (freeSectorReciprocalCellOffset T θ' q))
  calc
    _ = f (z.1 * freeSectorReciprocalCellPoint T c.1 (freeSectorReciprocalCellOffset T θ' q)) :=
      congrArg (fun x => f (z.1 * x)) h.symm
    _ = _ := by simp only [freeSectorReciprocalCellPoint, mul_assoc]

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. Integrating the sum of the
translated reciprocal-cell pullbacks over the angular offset square gives
the bulk integral multiplied by the number of cells. The identity holds
for every boundary character, including singular ones. The reference
measure on the offset square is ordinary Lebesgue measure. -/
theorem freeSector_integral_reciprocalCellSum (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) (hf : Measurable f)
    (hi : Integrable (f ∘ freeSectorAngularPoint) freeSectorAngularVolume) :
    (∫ u in freeSectorPrincipalSquare,
        ∑ z : ↥(freeSectorCharacterGrid T θ), f (freeSectorReciprocalCellPoint T z.1 u)
        ∂((volume : Measure ℝ).prod volume)) =
      freeSectorVolume T * ∫ u in freeSectorPrincipalSquare, f (freeSectorMomentumPoint u)
        ∂((volume : Measure ℝ).prod volume) := by
  obtain ⟨θₐ, rfl⟩ := freeSectorAngularPoint_surjective θ
  let θ := freeSectorAngularPoint θₐ
  let χ := fun p => freeSectorAngularPeriod T p - θₐ
  let F := fun p => ∑ z : ↥(freeSectorCharacterGrid T θ),
    f (freeSectorReciprocalCellPoint T z.1 (freeSectorPrincipalAngles (freeSectorAngularPoint p)))
  have hF : Measurable F :=
    Finset.measurable_sum _ fun z _ => hf.comp
      ((freeSectorReciprocalCellPoint_continuous T z.1).measurable.comp
        (freeSectorPrincipalAngles_measurable.comp freeSectorAngularPoint_continuous.measurable))
  let freeSectorAngularVolumeHaar : freeSectorAngularVolume.IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (AddCircle (2 * Real.pi))).prod volume).IsAddHaarMeasure
  have hχ : MeasurePreserving χ freeSectorAngularVolume freeSectorAngularVolume := by
    simpa [χ, sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right freeSectorAngularVolume (-θₐ)).comp
        (freeSectorAngularPeriod_preserves T)
  change (∫ u, ∑ z : ↥(freeSectorCharacterGrid T θ),
      f (freeSectorReciprocalCellPoint T z.1 u) ∂squareMeasure) =
    freeSectorVolume T * ∫ u, f (freeSectorMomentumPoint u) ∂squareMeasure
  have hsq : ∀ᵐ u ∂squareMeasure, u ∈ freeSectorPrincipalSquare :=
    ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  calc
    _ = ∫ u, F (freeSectorAngularLift u) ∂squareMeasure := by
      apply integral_congr_ae
      filter_upwards [hsq] with u hu
      dsimp [F]
      rw [freeSectorAngularSquareAngles u hu]
    _ = ∫ p, F p ∂freeSectorAngularVolume := by
      rw [← freeSectorAngularLift_preserves.map_eq,
        integral_map freeSectorAngularLift_preserves.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ p, F (χ p) ∂freeSectorAngularVolume := by
      nth_rw 1 [← hχ.map_eq]
      exact integral_map hχ.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ p, ∑ z : ↥(freeSectorCharacterGrid T 1),
        f (z.1 * freeSectorAngularPoint p) ∂freeSectorAngularVolume := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
        (freeSectorAngularCell_reindex T θₐ p f).symm)
    _ = ∑ _z : ↥(freeSectorCharacterGrid T 1),
        ∫ p, f (freeSectorAngularPoint p) ∂freeSectorAngularVolume := by
      have ht (z : ↥(freeSectorCharacterGrid T 1)) :
          Integrable (fun p => f (z.1 * freeSectorAngularPoint p)) freeSectorAngularVolume := by
        obtain ⟨q, hq⟩ := freeSectorAngularPoint_surjective z.1
        simpa only [Function.comp_def, freeSectorAngularPoint_add, hq] using
          (measurePreserving_add_left freeSectorAngularVolume q).integrable_comp_of_integrable hi
      rw [integral_finsetSum _ (fun z _ => ht z)]
      apply Finset.sum_congr rfl
      intro z _
      obtain ⟨q, hq⟩ := freeSectorAngularPoint_surjective z.1
      simp_rw [← hq, ← freeSectorAngularPoint_add]
      exact integral_add_left_eq_self (μ := freeSectorAngularVolume) (f ∘ freeSectorAngularPoint) q
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        freeSectorCharacterGrid_card]
      congr 1
      calc
        _ = ∫ u, f (freeSectorAngularPoint (freeSectorAngularLift u)) ∂squareMeasure := by
          rw [← freeSectorAngularLift_preserves.map_eq]
          exact integral_map (f := fun p => f (freeSectorAngularPoint p))
            freeSectorAngularLift_preserves.measurable.aemeasurable
            (hf.comp freeSectorAngularPoint_continuous.measurable).aestronglyMeasurable
        _ = _ := by simp only [freeSectorAngularPoint_lift]

/-- A measurable Fourier-torus function is angularly integrable exactly
when its lift is integrable on the principal square. -/
theorem freeSector_integrable_angular_iff {f : Circle × Circle → ℝ} (hf : Measurable f) :
    Integrable (f ∘ freeSectorAngularPoint) freeSectorAngularVolume ↔
      IntegrableOn (f ∘ freeSectorMomentumPoint) freeSectorPrincipalSquare (volume.prod volume) := by
  have h := freeSectorAngularLift_preserves.integrable_comp
    (hf.comp freeSectorAngularPoint_continuous.measurable).aestronglyMeasurable
  simp only [Function.comp_def, freeSectorAngularPoint_lift] at h
  exact h.symm

/-- Integrability on the angular torus gives integrability of the pullback
to the offset square of each reciprocal cell. -/
theorem freeSector_integrable_reciprocalCell (T : RGTorusShape) {θ z : Circle × Circle}
    (hz : z ∈ freeSectorCharacterGrid T θ) {f : Circle × Circle → ℝ} (hf : Measurable f)
    (hi : Integrable (f ∘ freeSectorAngularPoint) freeSectorAngularVolume) :
    IntegrableOn (f ∘ freeSectorReciprocalCellPoint T z) freeSectorPrincipalSquare
      (volume.prod volume) := by
  obtain ⟨θₐ, rfl⟩ := freeSectorAngularPoint_surjective θ
  let θ := freeSectorAngularPoint θₐ
  let χ := fun p => freeSectorAngularPeriod T p - θₐ
  let F := fun p => ∑ w : ↥(freeSectorCharacterGrid T θ),
    |f (freeSectorReciprocalCellPoint T w.1 (freeSectorPrincipalAngles (freeSectorAngularPoint p)))|
  have hF : Measurable F :=
    Finset.measurable_sum _ fun w _ => hf.abs.comp
      ((freeSectorReciprocalCellPoint_continuous T w.1).measurable.comp
        (freeSectorPrincipalAngles_measurable.comp freeSectorAngularPoint_continuous.measurable))
  let freeSectorAngularVolumeHaar : freeSectorAngularVolume.IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (AddCircle (2 * Real.pi))).prod volume).IsAddHaarMeasure
  have hχ : MeasurePreserving χ freeSectorAngularVolume freeSectorAngularVolume := by
    simpa [χ, sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right freeSectorAngularVolume (-θₐ)).comp
        (freeSectorAngularPeriod_preserves T)
  have hFi : Integrable F freeSectorAngularVolume := by
    apply (hχ.integrable_comp hF.aestronglyMeasurable).mp
    have ht (w : ↥(freeSectorCharacterGrid T 1)) :
        Integrable (fun p => |f (w.1 * freeSectorAngularPoint p)|) freeSectorAngularVolume := by
      obtain ⟨q, hq⟩ := freeSectorAngularPoint_surjective w.1
      simpa only [Function.comp_def, freeSectorAngularPoint_add, hq, Real.norm_eq_abs] using
        (measurePreserving_add_left freeSectorAngularVolume q).integrable_comp_of_integrable hi.norm
    refine (integrable_finsetSum Finset.univ (fun w _ => ht w)).congr ?_
    exact Filter.Eventually.of_forall fun p =>
      freeSectorAngularCell_reindex T θₐ p (fun w => |f w|)
  change Integrable (f ∘ freeSectorReciprocalCellPoint T z) squareMeasure
  refine (freeSectorAngularLift_preserves.integrable_comp_of_integrable hFi).mono'
    (hf.comp (freeSectorReciprocalCellPoint_continuous T z).measurable).aestronglyMeasurable ?_
  have hsq : ∀ᵐ u ∂squareMeasure, u ∈ freeSectorPrincipalSquare :=
    ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [hsq] with u hu
  simp only [Function.comp_apply, Real.norm_eq_abs]
  unfold F
  rw [freeSectorAngularSquareAngles u hu]
  exact Finset.single_le_sum (f := fun w : ↥(freeSectorCharacterGrid T θ) =>
    |f (freeSectorReciprocalCellPoint T w.1 u)|) (fun w _ => abs_nonneg _)
    (Finset.mem_univ (⟨z, hz⟩ : ↥(freeSectorCharacterGrid T θ)))

end

end TiltedIsing.Impl.RG

end
