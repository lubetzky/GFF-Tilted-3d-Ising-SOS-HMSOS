-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceRemote
public import TiltedIsing.Impl.Sector.FreeCentralSectorComparisonStencil

/-! # The stencil error in the inverse-scale neighborhoods of the free nodes -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

private abbrev offsetMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare

local instance offsetMeasureFinite :
    IsFiniteMeasure (((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare) := by
  refine ⟨?_⟩
  simp [freeSectorPrincipalSquare, Measure.prod_prod, Real.volume_Ioc, ENNReal.mul_lt_top]

/-- The translated logarithmic comparison is measurable on the Fourier torus,
including at the two nodes. -/
theorem freeSectorNodalLogDifference_measurable (ρ : OpenDensitySimplex)
    (M : Matrix (Fin 2) (Fin 2) ℝ) : Measurable (freeSectorNodalLogDifference ρ M) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hs : Continuous (freeSectorGridSymbol ρ) := by
    unfold freeSectorGridSymbol
    exact (continuous_const.add (continuous_const.mul (hc.comp continuous_fst))).add
      (continuous_const.mul (hc.comp continuous_snd))
  have hr : Measurable (freeSectorReferenceLogFactor M) := by
    let a (z : Circle × Circle) : Matrix (Fin 2) (Fin 2) ℝ × (ℂ × ℂ) :=
      (M, ((z.1 : ℂ), (z.2⁻¹ : Circle)))
    have ha : Continuous a :=
      continuous_const.prodMk ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd.inv))
    exact (freeSectorReferenceSymbol_continuous.comp ha).measurable.log.div_const 2
  exact ((hs.norm.measurable.log).sub (hr.comp (continuous_div_right' _).measurable)).sub
    (hr.comp (continuous_div_right' _).measurable)

/-- A Fourier node has at most one offset in a half-open reciprocal cell and
therefore is hit on a null set of offsets. -/
theorem freeSector_cellPoint_ae_ne {T : RGTorusShape} {θ z : Circle × Circle}
    (hz : z ∈ freeSectorCharacterGrid T θ) (p : Circle × Circle) :
    ∀ᵐ u ∂((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare,
      freeSectorReciprocalCellPoint T z u ≠ p := by
  let a := freeSectorReciprocalCellOffset T θ p
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc), offsetMeasure.ae_ne a]
    with u hu hne he
  have h := freeSectorReciprocalCellOffset_point hz hu
  rw [he] at h
  exact hne h.symm

private theorem offsetMean_add_const (f : ℝ × ℝ → ℝ) (c : ℝ) (hf : Integrable f offsetMeasure) :
    freeSectorOffsetMean (fun u => f u + c) = freeSectorOffsetMean f + c := by
  have hμ : offsetMeasure.real univ = (2 * Real.pi) ^ 2 := by
    simp [offsetMeasure, Measure.real, freeSectorPrincipalSquare, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring, Real.pi_pos.le, pow_two]
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ u, (f u + c) ∂offsetMeasure) =
    ((2 * Real.pi) ^ 2)⁻¹ * (∫ u, f u ∂offsetMeasure) + c
  rw [integral_add hf (integrable_const c), integral_const, hμ, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem offsetStencil_add_const (f : ℝ × ℝ → ℝ) (c : ℝ) :
    freeSectorOffsetStencil (fun u => f u + c) = freeSectorOffsetStencil f + c := by
  unfold freeSectorOffsetStencil
  ring

private theorem periodStep_neg_mem {T : RGTorusShape} {θ z : Circle × Circle}
    (hz : z ∈ freeSectorCharacterGrid T θ) (b : Bool) :
    freeSectorReciprocalCellPoint T z (-freeSectorPeriodStep b) ∈ freeSectorCharacterGrid T θ := by
  let d := freeSectorMomentumPoint (freeSectorReciprocalShift T (freeSectorPeriodStep b))
  have h := freeSectorPeriodStep_translate_mem T θ (z * d⁻¹) b
  change (z * d⁻¹) * d ∈ freeSectorCharacterGrid T θ ↔ z * d⁻¹ ∈ freeSectorCharacterGrid T θ at h
  rw [inv_mul_cancel_right] at h
  simpa only [freeSectorReciprocalCellPoint, freeSectorReciprocalShift_neg, freeSectorMomentumPoint_neg]
    using h.mp hz

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. For fixed compact density and shape
bounds, fixed radius in mesh units, and a tolerance, choose the Hessian
tolerance and size threshold. Every off-node comparison cell in that radius
has a stencil error at most the tolerance. The bounds on the comparison
also give its cell integrability. -/
theorem freeSector_reference_nearCell_stencil_le (K : Set OpenDensitySimplex)
    (hK : IsCompact K) (H R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (T : RGTorusShape),
      N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ σ ∈ K,
      (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
      ∀ θ : Circle × Circle,
      θ ≠ freeSectorMomentumCharacter T (freeFermiMomentum ρ) →
      θ ≠ freeSectorMomentumCharacter T (-freeFermiMomentum ρ) →
      ∀ z ∈ freeSectorCharacterGrid T θ, (T.scale : ℝ) * freeSectorNodeDistance ρ z ≤ R →
        let f := freeSectorNodalLogDifference ρ (freeSectorNodeHessian σ) ∘
          freeSectorReciprocalCellPoint T z
        IntegrableOn f freeSectorPrincipalSquare (volume.prod volume) ∧
        |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤ ε := by
  obtain ⟨δ, r, hδ, hr, hlocal⟩ := freeSector_nodalLogDifference_near_constant K hK
    (show 0 < ε / 2 by positivity)
  let A := 2 * max 1 H * Real.pi
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((R + A) / r)
  refine ⟨δ, hδ, N₀, ?_⟩
  intro T hN hT ρ hρ σ hσ hM θ hθ₁ hθ₂ z hz hnear f
  have hn : 0 < (T.scale : ℝ) := by positivity
  have hn' : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
  have hsmall : (R + A) / (T.scale : ℝ) < r := by
    rw [div_lt_iff₀ hn]
    exact mul_comm (T.scale : ℝ) r ▸ (div_lt_iff₀ hr).mp (hN₀.trans_le hn')
  obtain ⟨positive, hmin⟩ : ∃ b : Bool,
      freeSectorAngularDistance (if b then freeFermiMomentum ρ else -freeFermiMomentum ρ) z =
        freeSectorNodeDistance ρ z := by
    rcases le_total (freeSectorAngularDistance (freeFermiMomentum ρ) z)
      (freeSectorAngularDistance (-freeFermiMomentum ρ) z) with h | h
    · exact ⟨true, (min_eq_left h).symm⟩
    · exact ⟨false, (min_eq_right h).symm⟩
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  let M := freeSectorNodeHessian σ
  let c := freeSectorReferenceLogFactor M (freeSectorMomentumPoint p / freeSectorMomentumPoint (-p))
  let g := fun u => f u + c
  have hgrid (y : Circle × Circle) (hy : y ∈ freeSectorCharacterGrid T θ) :
      y ≠ freeSectorMomentumPoint p := by
    intro he
    have hc := mem_freeSectorCharacterGrid.mp hy
    rw [he, freeSectorPeriodCharacter_momentumPoint] at hc
    cases positive
    · exact hθ₂ hc.symm
    · exact hθ₁ hc.symm
  obtain ⟨k, hk, hkd⟩ := freeSectorAngularDistance_exists_lift p z
  have hkR : ‖k - p‖ ≤ R / (T.scale : ℝ) := by
    rw [hkd, hmin, le_div_iff₀ hn, mul_comm]
    exact hnear
  have hsample (u : ℝ × ℝ)
      (hs : ‖freeSectorReciprocalShift T u‖ ≤ A / (T.scale : ℝ))
      (hne : freeSectorReciprocalCellPoint T z u ≠ freeSectorMomentumPoint p) :
      |g u| ≤ ε / 2 := by
    let q := k - p + freeSectorReciprocalShift T u
    have he : p + q = k + freeSectorReciprocalShift T u := by dsimp [q]; abel
    have hp : freeSectorMomentumPoint (p + q) = freeSectorReciprocalCellPoint T z u := by
      rw [he, freeSectorMomentumPoint_add, hk, freeSectorReciprocalCellPoint]
    have hq : 0 < ‖q‖ := norm_pos_iff.mpr fun h => hne (by simpa only [h, add_zero] using hp.symm)
    have hfq : ‖q‖ < r := ((norm_add_le _ _).trans
      ((add_le_add hkR hs).trans_eq (add_div _ _ _).symm)).trans_lt hsmall
    have h := hlocal ρ hρ σ hσ hM q hq hfq positive
    dsimp only at h
    rw [show (if positive = true then freeFermiMomentum ρ else -freeFermiMomentum ρ) = p from rfl, hp] at h
    exact h
  have hzero : |g 0| ≤ ε / 2 := by
    apply hsample
    · have he : freeSectorReciprocalShift T 0 = 0 := by
        apply Prod.ext <;> simp [freeSectorReciprocalShift, freeSectorLogWeightTilt]
      rw [he, norm_zero]
      exact (freeSectorFarRadius_pos T H).le
    · rw [freeSectorReciprocalCellPoint_zero]
      exact hgrid z hz
  have hpos (b : Bool) : |g (freeSectorPeriodStep b)| ≤ ε / 2 :=
    hsample _ (freeSectorReciprocalShift_periodStep_le T H hT b)
      (hgrid _ ((freeSectorPeriodStep_translate_mem T θ z b).mpr hz))
  have hneg (b : Bool) : |g (-freeSectorPeriodStep b)| ≤ ε / 2 := by
    apply hsample _ _ (hgrid _ (periodStep_neg_mem hz b))
    rw [freeSectorReciprocalShift_neg, norm_neg]
    exact freeSectorReciprocalShift_periodStep_le T H hT b
  have hAE : ∀ᵐ u ∂offsetMeasure, |g u| ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc),
        freeSector_cellPoint_ae_ne hz (freeSectorMomentumPoint p)] with u hu hne
    apply hsample _ _ hne
    refine (freeSectorReciprocalShift_norm_of_mem T H hT hu).trans ?_
    apply div_le_div_of_nonneg_right _ hn.le
    dsimp [A]
    gcongr
    exact le_max_right _ _
  have hshift : Continuous (freeSectorReciprocalShift T) := by
    change Continuous (fun u : ℝ × ℝ =>
      (T.basis.i₁₁ * u.1 + T.basis.i₂₁ * u.2, -(T.basis.i₁₂ * u.1 + T.basis.i₂₂ * u.2)))
    fun_prop
  have hcell : Continuous (freeSectorReciprocalCellPoint T z) :=
    continuous_const.mul (freeSectorMomentumPoint_continuous.comp hshift)
  have hmf : Measurable f := (freeSectorNodalLogDifference_measurable ρ M).comp hcell.measurable
  have hig : Integrable g offsetMeasure :=
    Integrable.of_bound (hmf.add measurable_const).aestronglyMeasurable _ (by
      simpa only [Real.norm_eq_abs] using hAE)
  have hf : Integrable f offsetMeasure := by
    convert hig.sub (integrable_const c) using 1
    funext u
    exact (add_sub_cancel_right (f u) c).symm
  refine ⟨hf, ?_⟩
  have h := freeSectorOffsetStencil_sub_mean_le_of_ae g hzero hpos hneg hAE
  change |freeSectorOffsetStencil (fun u => f u + c) -
    freeSectorOffsetMean (fun u => f u + c)| ≤ 2 * (ε / 2) at h
  rw [offsetStencil_add_const, offsetMean_add_const f c hf] at h
  convert h using 2 <;> ring

end

end TiltedIsing.Impl.RG

end
