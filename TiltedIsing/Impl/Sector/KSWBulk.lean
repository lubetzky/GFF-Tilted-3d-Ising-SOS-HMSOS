-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.KSWProjectGrid

/-! # The two fundamental-domain formulas for the reference bulk term -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Set MeasureTheory TiltedIsing.Impl.RG
open scoped ENNReal Topology

noncomputable section

private theorem integral_piFinTwo_unitSquare (f : ℝ × ℝ → ℝ) :
    (∫ x in Icc (0 : I2 → ℝ) 1, f (x 0, x 1)) =
      ∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, f q ∂((volume : Measure ℝ).prod volume) := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have he := volume_preserving_finTwoArrow ℝ
  have hpre : e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : I2 → ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_prod, mem_Icc]
    constructor
    · intro h
      constructor
      · intro i
        fin_cases i
        · exact h.1.1
        · exact h.2.1
      · intro i
        fin_cases i
        · exact h.1.2
        · exact h.2.2
    · exact fun h => ⟨⟨h.1 0, h.2 0⟩, h.1 1, h.2 1⟩
  have h := he.restrict_preimage_emb e.measurableEmbedding (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  rw [hpre] at h
  change (∫ x in Icc (0 : I2 → ℝ) 1, f (e x)) = _
  rw [h.integral_comp e.measurableEmbedding]
  change (∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f q ∂((volume : Measure ℝ).prod volume)) = _
  simp only [← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem integral_scale_unitSquare (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫ q in Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1, f (a * q.1, a * q.2)
      ∂((volume : Measure ℝ).prod volume)) =
      (a ^ 2)⁻¹ * ∫ q in Ioc (0 : ℝ) a ×ˢ Ioc (0 : ℝ) a, f q ∂((volume : Measure ℝ).prod volume) := by
  let k := ENNReal.ofReal a⁻¹
  have hscale : MeasurePreserving (a * ·) volume (k • (volume : Measure ℝ)) :=
    ⟨measurable_const_mul _, by simpa only [k, abs_of_pos (inv_pos.mpr ha)] using Real.map_volume_mul_left ha.ne'⟩
  have hpre : (a * ·) ⁻¹' Ioc (0 : ℝ) a = Ioc 0 1 := by
    ext x
    simp only [mem_preimage, mem_Ioc, mul_pos_iff_of_pos_left ha]
    rw [show a * x ≤ a ↔ x ≤ 1 by simpa only [mul_one] using
      (mul_le_mul_iff_right₀ ha : a * x ≤ a * 1 ↔ x ≤ 1)]
  have h := hscale.restrict_preimage (s := Ioc 0 a) measurableSet_Ioc
  rw [hpre, Measure.restrict_smul] at h
  have hp := h.prod h
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hp
  simp only [← Measure.prod_restrict]
  change (∫ q, f (Prod.map (a * ·) (a * ·) q) ∂((volume.restrict (Ioc 0 1)).prod
    (volume.restrict (Ioc 0 1)))) = _
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable, hp.map_eq]
  rw [integral_smul_measure, smul_eq_mul]
  simp [k, ENNReal.toReal_mul, inv_nonneg.mpr ha.le, pow_two]

private theorem integral_angular_rectangles (f : FreeSectorAngularTorus → ℝ) (hf : Measurable f) :
    (∫ q in Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ioc (0 : ℝ) (2 * Real.pi),
      f ((q.1 : AddCircle (2 * Real.pi)), (q.2 : AddCircle (2 * Real.pi)))
      ∂((volume : Measure ℝ).prod volume)) =
    ∫ q in freeSectorPrincipalSquare,
      f ((q.1 : AddCircle (2 * Real.pi)), -(q.2 : AddCircle (2 * Real.pi)))
      ∂((volume : Measure ℝ).prod volume) := by
  let p := 2 * Real.pi
  let positivePeriod : Fact (0 < p) := ⟨by dsimp [p]; positivity⟩
  have h0 := AddCircle.measurePreserving_mk p 0
  rw [zero_add] at h0
  have hπ := AddCircle.measurePreserving_mk p (-Real.pi)
  rw [show -Real.pi + p = Real.pi by dsimp [p]; ring] at hπ
  have hneg := (Measure.measurePreserving_neg (volume : Measure (AddCircle p))).comp hπ
  have h1 := h0.prod h0
  have h2 := hπ.prod hneg
  unfold freeSectorPrincipalSquare
  simp only [← Measure.prod_restrict]
  change (∫ q, f (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle p) q)
    ∂((volume.restrict (Ioc 0 p)).prod (volume.restrict (Ioc 0 p)))) =
    ∫ q, f (Prod.map ((↑) : ℝ → AddCircle p) (fun x : ℝ => -(x : AddCircle p)) q)
      ∂((volume.restrict (Ioc (-Real.pi) Real.pi)).prod (volume.restrict (Ioc (-Real.pi) Real.pi)))
  calc
    _ = ∫ q, f q ∂freeSectorAngularVolume := by
      have h := integral_map (f := f) (μ := (volume.restrict (Ioc 0 p)).prod
        (volume.restrict (Ioc 0 p))) h1.measurable.aemeasurable hf.aestronglyMeasurable
      rw [h1.map_eq] at h
      exact h.symm
    _ = _ := by
      have h := integral_map (f := f) (μ := (volume.restrict (Ioc (-Real.pi) Real.pi)).prod
        (volume.restrict (Ioc (-Real.pi) Real.pi))) h2.measurable.aemeasurable hf.aestronglyMeasurable
      rw [h2.map_eq] at h
      exact h

/-- The KSW bulk term and the project half-log average agree exactly.
This accounts for the half-log, the angular Jacobian, and the second
Fourier-coordinate reflection. -/
theorem referenceBulk_eq_ksw (σ : OpenDensitySimplex) :
    bulk (freeSectorReferenceSymbol (freeSectorNodeHessian σ)) = freeSectorReferenceBulk σ := by
  let H := freeSectorNodeHessian σ
  let f : FreeSectorAngularTorus → ℝ := fun q => Real.log
    (freeSectorReferenceSymbol H ((q.1.toCircle : ℂ), (q.2.toCircle : ℂ)))
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hF (i : Bool) : Continuous (fun q : FreeSectorAngularTorus =>
      (if i then (q.1.toCircle : ℂ) else (q.2.toCircle : ℂ))) := by
    cases i
    · exact hc.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    · exact hc.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  have hf : Measurable f := (freeSectorReferenceSymbol_continuous.comp
    (continuous_const.prodMk ((hF true).prodMk (hF false)))).measurable.log
  let g : ℝ × ℝ → ℝ := fun q => f ((q.1 : AddCircle (2 * Real.pi)), (q.2 : AddCircle (2 * Real.pi)))
  let positivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hm := (AddCircle.measurePreserving_mk (2 * Real.pi) 0).measurable
  have hg : Measurable g := hf.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
  have hphase (x : ℝ) :
      phase x = (AddCircle.toCircle ((2 * Real.pi * x : ℝ) : AddCircle (2 * Real.pi)) : ℂ) := by
    rw [phase, AddCircle.toCircle_apply_mk, div_self (by positivity : 2 * Real.pi ≠ 0), one_mul,
      Circle.coe_exp]
    push_cast
    ring
  have he : (fun x : I2 → ℝ => Real.log (freeSectorReferenceSymbol H (torusChart x))) =
      fun x => g (2 * Real.pi * x 0, 2 * Real.pi * x 1) := by
    funext x
    simp only [torusChart, hphase, g, f]
  rw [bulk, he, integral_piFinTwo_unitSquare (fun q => g (2 * Real.pi * q.1, 2 * Real.pi * q.2)),
    integral_scale_unitSquare g hg (by positivity), integral_angular_rectangles f hf]
  unfold freeSectorReferenceBulk freeSectorOffsetMean
  have hlog (u : ℝ × ℝ) :
      freeSectorReferenceLogFactor H (freeSectorMomentumPoint u) =
        f ((u.1 : AddCircle (2 * Real.pi)), -(u.2 : AddCircle (2 * Real.pi))) / 2 := by
    simp only [freeSectorReferenceLogFactor, f, freeSectorMomentumPoint, ← Circle.exp_neg,
      ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk,
      div_self (by positivity : 2 * Real.pi ≠ 0), one_mul]
  have hfun : (freeSectorReferenceLogFactor (freeSectorNodeHessian σ) ∘ freeSectorMomentumPoint) =
      fun u : ℝ × ℝ => f ((u.1 : AddCircle (2 * Real.pi)), -(u.2 : AddCircle (2 * Real.pi))) / 2 :=
    funext hlog
  rw [hfun, integral_div]
  ring

end

end TiltedIsing.KSWDraft

end
