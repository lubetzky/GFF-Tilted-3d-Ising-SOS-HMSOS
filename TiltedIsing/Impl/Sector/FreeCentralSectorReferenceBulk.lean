-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceFarCells

import TiltedIsing.Impl.Sector.FreeCentralSectorSymbolFamilies
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Bulk normalization of the reference log comparison -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

private theorem referenceLogFactor_measurable (H : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (freeSectorReferenceLogFactor H) := by
  let f (z : Circle × Circle) : Matrix (Fin 2) (Fin 2) ℝ × (ℂ × ℂ) :=
    (H, ((z.1 : ℂ), (z.2⁻¹ : Circle)))
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hf : Continuous f :=
    continuous_const.prodMk ((hcoe.comp continuous_fst).prodMk (hcoe.comp continuous_snd.inv))
  exact (freeSectorReferenceSymbol_continuous.comp hf).measurable.log.div_const 2

private theorem referenceLogFactor_chart (σ : OpenDensitySimplex) (q : ℝ × ℝ) :
    freeSectorReferenceLogFactor (freeSectorNodeHessian σ) (freeSectorMomentumPoint q) =
      Real.log (freeSectorReflectedAngular σ q) / 2 := by
  simp only [freeSectorReferenceLogFactor, freeSectorReflectedAngular, freeSectorReferenceAngular,
    freeSectorMomentumPoint, Matrix.cons_val_zero, Matrix.cons_val_one, ← Circle.exp_neg, Circle.coe_exp]

/-- The reference log factor is integrable on the angular torus. Its
quadratic zero is bounded below by the square of either lift coordinate. -/
theorem freeSector_referenceLogFactor_integrable (σ : OpenDensitySimplex) :
    Integrable (freeSectorReferenceLogFactor (freeSectorNodeHessian σ) ∘ freeSectorAngularPoint)
      freeSectorAngularVolume := by
  rw [freeSector_integrable_angular_iff (referenceLogFactor_measurable _)]
  let I := Ioc (-Real.pi) Real.pi
  let μ : Measure ℝ := volume.restrict I
  let ν := μ.prod μ
  have hν : ν = ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare := by
    rw [show ν = (volume.restrict I).prod (volume.restrict I) from rfl, Measure.prod_restrict]
    rfl
  rw [IntegrableOn, ← hν]
  obtain ⟨c, _, hc, _, h⟩ := freeSector_reflectedAngular_bounds {σ} isCompact_singleton
  obtain ⟨hs, _, hl, _⟩ := h σ rfl
  let f := freeSectorReflectedAngular σ
  have hle (q : ℝ × ℝ) (hq : q ∈ freeSectorPrincipalSquare) : c * |q.1| ^ 2 ≤ f q := by
    have hd : freeSectorAngularDistance 0 (freeSectorMomentumPoint q) = ‖q‖ := by
      rw [freeSectorAngularDistance, show freeSectorMomentumPoint 0 = 1 by simp [freeSectorMomentumPoint],
        div_one, freeSectorPrincipalAngles_momentumPoint hq]
    have he : c * freeSectorAngularDistance 0 (freeSectorMomentumPoint q) ^ 2 ≤ f q := hl q
    rw [hd] at he
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le q) 2) hc.le).trans he
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)).exists_bound_of_continuousOn
      hs.continuous.continuousOn
  have ham : ∀ᵐ q ∂ν, q ∈ freeSectorPrincipalSquare := by
    rw [hν]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hne : ∀ᵐ q ∂ν, q.1 ≠ 0 := by
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [μ.ae_ne 0] with x hx
      exact Filter.Eventually.of_forall fun _ => hx
    · exact measurable_fst (measurableSet_singleton 0).compl
  have hlog : Integrable (fun u : ℝ => |Real.log u|) μ :=
    (intervalIntegral.intervalIntegrable_log'.1.abs :
      IntegrableOn (fun u : ℝ => |Real.log u|) I volume)
  have hconst : ∀ a : ℝ, Integrable (fun _ => a) μ := fun a =>
    integrable_const_iff.mpr (Or.inr ⟨by simp [μ, I, Real.volume_Ioc]⟩)
  have hprod : Integrable (fun q : ℝ × ℝ => |Real.log q.1|) ν := by
    simpa [ν] using hlog.mul_prod (hconst 1)
  have hB (a : ℝ) : Integrable (fun _ => a) ν := by
    simpa only [mul_one] using (hconst a).mul_prod (hconst 1)
  have hm : AEStronglyMeasurable
      (freeSectorReferenceLogFactor (freeSectorNodeHessian σ) ∘ freeSectorMomentumPoint) ν :=
    ((referenceLogFactor_measurable _).comp freeSectorMomentumPoint_continuous.measurable).aestronglyMeasurable
  refine (((hB (|Real.log c| + |Real.log (max 1 M)|)).add (hprod.const_mul 2))).mono' hm ?_
  filter_upwards [ham, hne] with q hq hq0
  have hq' : q ∈ Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hq
  have hcq : 0 < c * |q.1| ^ 2 := mul_pos hc (sq_pos_of_pos (abs_pos.mpr hq0))
  have hfpos := hcq.trans_le (hle q hq)
  have hlu := Real.log_le_log hcq (hle q hq)
  rw [Real.log_mul hc.ne' (sq_pos_of_pos (abs_pos.mpr hq0)).ne', Real.log_pow, Real.log_abs] at hlu
  have huu := Real.log_le_log hfpos
    (show f q ≤ max 1 M from (le_abs_self _).trans ((hM q hq').trans (le_max_right _ _)))
  rw [Function.comp_apply, referenceLogFactor_chart, Real.norm_eq_abs]
  change |Real.log (f q) / 2| ≤ |Real.log c| + |Real.log (max 1 M)| + 2 * |Real.log q.1|
  apply abs_le.mpr
  constructor
  · norm_num at hlu
    linarith only [hlu, neg_abs_le (Real.log c), neg_abs_le (Real.log q.1),
      abs_nonneg (Real.log c), abs_nonneg (Real.log q.1), abs_nonneg (Real.log (max 1 M))]
  · linarith only [huu, le_abs_self (Real.log (max 1 M)), abs_nonneg (Real.log (max 1 M)),
      abs_nonneg (Real.log c), abs_nonneg (Real.log q.1)]

/-- Angular average of the half-log of a fixed reference symbol. -/
def freeSectorReferenceBulk (σ : OpenDensitySimplex) : ℝ :=
  freeSectorOffsetMean (freeSectorReferenceLogFactor (freeSectorNodeHessian σ) ∘ freeSectorMomentumPoint)

private theorem sum_offsetMean_eq (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) (hf : Measurable f)
    (hi : Integrable (f ∘ freeSectorAngularPoint) freeSectorAngularVolume) :
    (∑ z ∈ freeSectorCharacterGrid T θ, freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)) =
      freeSectorVolume T * freeSectorOffsetMean (f ∘ freeSectorMomentumPoint) := by
  have hcell (z : Circle × Circle) (hz : z ∈ freeSectorCharacterGrid T θ) :=
    freeSector_integrable_reciprocalCell T hz hf hi
  simp only [freeSectorOffsetMean, Function.comp_apply]
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · simp only [← Finset.sum_coe_sort (freeSectorCharacterGrid T θ)]
    rw [freeSector_integral_reciprocalCellSum T θ f hf hi]
    ring
  · exact hcell

private theorem offsetMean_translate_cell (T : RGTorusShape) (p z : Circle × Circle)
    (f : Circle × Circle → ℝ) :
    freeSectorOffsetMean (fun u => f (freeSectorReciprocalCellPoint T z u / p)) =
      freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T (z / p)) := by
  congr 1
  funext u
  simp only [freeSectorReciprocalCellPoint, Function.comp_apply, div_eq_mul_inv]
  rw [mul_right_comm]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. After subtracting the two translated
fixed-symbol bulk normalizations, the remaining centered log error is uniformly
small when both Hessians are close and the moving twist misses the two nodes. -/
theorem freeSector_referenceLogProducts_compare (K : Set OpenDensitySimplex)
    (hK : IsCompact K) (H ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ T : RGTorusShape,
      N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ σ ∈ K,
      (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
      ∀ θ : Circle × Circle,
      θ ≠ freeSectorMomentumCharacter T (freeFermiMomentum ρ) →
      θ ≠ freeSectorMomentumCharacter T (-freeFermiMomentum ρ) →
      let p := freeFermiMomentum ρ
      let M := freeSectorNodeHessian σ
      let V := freeSectorVolume T
      let g := fun φ => (∑ z ∈ freeSectorCharacterGrid T φ, freeSectorReferenceLogFactor M z) -
        V * freeSectorReferenceBulk σ
      |((∑ z ∈ freeSectorCharacterGrid T θ, freeSectorLogSymbol ρ z) -
        V * freeSectorPressure ρ) -
        g (θ / freeSectorMomentumCharacter T p) -
        g (θ / freeSectorMomentumCharacter T (-p))| ≤ ε := by
  obtain ⟨δ, hδ, N₀, h⟩ := freeSectorReferenceCenteredLogStatement K hK H ε hε
  refine ⟨δ, hδ, N₀, ?_⟩
  intro T hN hT ρ hρ σ hσ hd θ hp hn p M V g
  let F := freeSectorReferenceLogFactor M
  let G := freeSectorNodalLogDifference ρ M
  have hF : Measurable F := referenceLogFactor_measurable M
  have hFi : Integrable (F ∘ freeSectorAngularPoint) freeSectorAngularVolume :=
    freeSector_referenceLogFactor_integrable σ
  have hm (q : ℝ × ℝ) :
      (∑ z ∈ freeSectorCharacterGrid T θ, freeSectorOffsetMean
          (fun u => F (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint q))) =
        V * freeSectorReferenceBulk σ := by
    simp only [offsetMean_translate_cell]
    exact (freeSector_sum_characterGrid_div T θ (freeSectorMomentumPoint q)
      (fun z => freeSectorOffsetMean (F ∘ freeSectorReciprocalCellPoint T z))).trans
      (sum_offsetMean_eq T _ F hF hFi)
  have hsplit (z : Circle × Circle) (hz : z ∈ freeSectorCharacterGrid T θ) :
      freeSectorOffsetMean (G ∘ freeSectorReciprocalCellPoint T z) =
        freeSectorCellLogMean T ρ z -
        freeSectorOffsetMean (fun u => F (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint p)) -
        freeSectorOffsetMean (fun u => F (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint (-p))) := by
    have hi := freeSectorLogSymbol_cell_integrable T (ρ := ρ) hz
    have hr (q : ℝ × ℝ) : IntegrableOn
        (fun u => F (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint q))
        freeSectorPrincipalSquare (volume.prod volume) := by
      have hχ : z / freeSectorMomentumPoint q ∈
          freeSectorCharacterGrid T (θ / freeSectorMomentumCharacter T q) := by
        rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_div,
          freeSectorPeriodHom_apply, freeSectorPeriodHom_apply, mem_freeSectorCharacterGrid.mp hz,
          freeSectorPeriodCharacter_momentumPoint]
      have he : (fun u => F (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint q)) =
          F ∘ freeSectorReciprocalCellPoint T (z / freeSectorMomentumPoint q) := by
        funext u
        simp only [freeSectorReciprocalCellPoint, Function.comp_apply, div_eq_mul_inv, mul_right_comm]
      rw [he]
      exact freeSector_integrable_reciprocalCell T hχ hF hFi
    rw [← freeSectorOffsetMean_logSymbol]
    unfold freeSectorOffsetMean
    let a := freeSectorLogSymbol ρ ∘ freeSectorReciprocalCellPoint T z
    let b q := fun u => F (freeSectorReciprocalCellPoint T z u / freeSectorMomentumPoint q)
    change _ * (∫ u in freeSectorPrincipalSquare, (a - b p - b (-p)) u ∂(volume.prod volume)) =
      _ * (∫ u in freeSectorPrincipalSquare, a u ∂(volume.prod volume)) -
      _ * (∫ u in freeSectorPrincipalSquare, b p u ∂(volume.prod volume)) -
      _ * (∫ u in freeSectorPrincipalSquare, b (-p) u ∂(volume.prod volume))
    rw [integral_sub' (hi.sub (hr p)) (hr (-p)), integral_sub' hi (hr p)]
    ring
  have hh := (h T hN hT ρ hρ σ hσ hd θ hp hn).2
  change |(∑ z ∈ freeSectorCharacterGrid T θ, (G z -
    freeSectorOffsetMean (G ∘ freeSectorReciprocalCellPoint T z)))| ≤ ε at hh
  rw [Finset.sum_sub_distrib, freeSector_sum_nodalLogDifference] at hh
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    freeSector_sum_cellLogMean, hm p, hm (-p)] at hh
  convert hh using 2
  dsimp [g, F, M, p, V]
  ring

end

end TiltedIsing.Impl.RG

end
