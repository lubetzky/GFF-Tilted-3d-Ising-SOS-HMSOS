-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorCellIntegral

import TiltedIsing.Impl.Dimers.TorusPressureLogTruncation

/-! # Reduction of the deleted product to two centered-cell estimates -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped Classical

noncomputable section

/-- The logarithm of the norm of the free Fourier symbol. -/
def freeSectorLogSymbol (ρ : OpenDensitySimplex) (z : Circle × Circle) : ℝ :=
  Real.log ‖freeSectorGridSymbol ρ z‖

private theorem freeSectorLogSymbol_measurable (ρ : OpenDensitySimplex) :
    Measurable (freeSectorLogSymbol ρ) := by
  have h : Continuous (freeSectorGridSymbol ρ) := by
    have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    change Continuous fun z : Circle × Circle =>
      1 + (freeWeights ρ 1 : ℂ) * (z.1 : ℂ) + (freeWeights ρ 2 : ℂ) * (z.2 : ℂ)
    fun_prop
  exact h.norm.measurable.log

private theorem restrict_principalSquare_eq :
    ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare =
      ((volume : Measure ℝ).prod volume).restrict momentumSquare := by
  unfold freeSectorPrincipalSquare momentumSquare
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private theorem freeSectorLogSymbol_integrable (ρ : OpenDensitySimplex) :
    Integrable (freeSectorLogSymbol ρ ∘ freeSectorAngularPoint) freeSectorAngularVolume := by
  apply (freeSector_integrable_angular_iff (freeSectorLogSymbol_measurable ρ)).mpr
  rw [IntegrableOn, restrict_principalSquare_eq]
  let w := Transfer.densityLiquidWeights ρ
  have hlog : IntegrableOn (fun k => Real.log ‖kasteleynSymbol w k‖ - Real.log w.a)
      momentumSquare (volume.prod volume) :=
    (kasteleynLogNorm_integrableOn_momentumSquare w).sub (integrableOn_const (by
      unfold momentumSquare
      rw [Measure.prod_prod]
      simp
      finiteness))
  apply hlog.congr
  filter_upwards [Dimers.kasteleynSymbol_ne_zero_ae_on_square w] with k hk
  simp only [Function.comp_apply, freeSectorLogSymbol, freeSectorGridSymbol_momentumPoint]
  rw [Transfer.densityLiquid_symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos w.a_pos, Real.log_mul w.a_pos.ne', add_sub_cancel_left]
  apply norm_ne_zero_iff.mpr
  intro hz
  exact hk (by rw [Transfer.densityLiquid_symbol, hz, mul_zero])

/-- The logarithmic symbol remains integrable on every translated cell,
including the two cells containing the zeros. -/
theorem freeSectorLogSymbol_cell_integrable (T : RGTorusShape) {ρ : OpenDensitySimplex}
    {θ z : Circle × Circle} (hz : z ∈ freeSectorCharacterGrid T θ) :
    IntegrableOn (freeSectorLogSymbol ρ ∘ freeSectorReciprocalCellPoint T z)
      freeSectorPrincipalSquare (volume.prod volume) :=
  freeSector_integrable_reciprocalCell T hz (freeSectorLogSymbol_measurable ρ)
    (freeSectorLogSymbol_integrable ρ)

/-- The average over the cell whose center is a free Fourier point. The
normalization is the area of the offset square, so the linear Jacobian
cancels from the physical cell average. -/
def freeSectorCellLogMean (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (z : Circle × Circle) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ * ∫ u in freeSectorPrincipalSquare,
    freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z u)
    ∂((volume : Measure ℝ).prod volume)

/-- The sum of all cell averages is exactly the volume times the bulk pressure. -/
theorem freeSector_sum_cellLogMean (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) :
    ∑ z ∈ freeSectorCharacterGrid T θ, freeSectorCellLogMean T ρ z =
      freeSectorVolume T * freeSectorPressure ρ := by
  let μ := ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare
  change ∑ z ∈ freeSectorCharacterGrid T θ, ((2 * Real.pi) ^ 2)⁻¹ *
    (∫ u, freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z u) ∂μ) = _
  rw [← Finset.mul_sum, ← integral_finsetSum]
  · have he : (fun u => ∑ z ∈ freeSectorCharacterGrid T θ,
        freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z u)) =
        (fun u => ∑ z : ↥(freeSectorCharacterGrid T θ),
          freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z.1 u)) := by
      funext u
      exact (Finset.sum_coe_sort _ _).symm
    rw [he]
    have h := freeSector_integral_reciprocalCellSum T θ (freeSectorLogSymbol ρ)
      (freeSectorLogSymbol_measurable ρ) (freeSectorLogSymbol_integrable ρ)
    rw [show (∫ u, ∑ z : ↥(freeSectorCharacterGrid T θ),
        freeSectorLogSymbol ρ (freeSectorReciprocalCellPoint T z.1 u) ∂μ) =
        freeSectorVolume T * ∫ u, freeSectorLogSymbol ρ (freeSectorMomentumPoint u) ∂μ from h]
    rw [freeSectorPressure, mul_left_comm]
    simp only [μ, restrict_principalSquare_eq, freeSectorLogSymbol,
      freeSectorGridSymbol_momentumPoint]
  · intro z hz
    exact freeSectorLogSymbol_cell_integrable T hz

/-- The centers at inverse-scale distance from one of the two free zeros.
The distance criterion uses any real lift, so cells near a seam of the
Fourier torus are treated in the same way as the other cells. -/
def freeSectorNearGrid (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (θ : Circle × Circle) (H : ℝ) : Finset (Circle × Circle) :=
  (freeSectorCharacterGrid T θ).filter fun z =>
    ∃ (positive : Bool) (k : ℝ × ℝ), freeSectorMomentumPoint k = z ∧
      ‖k - (if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ)‖ ≤
        4 * max 1 H * Real.pi / (T.scale : ℝ)

/-- The two deleted centers are in the near region. -/
theorem freeSectorSelectedGridMode_mem_near {T : RGTorusShape} {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) (ρ : OpenDensitySimplex) (θ : Circle × Circle)
    (positive : Bool) :
    freeSectorSelectedGridMode T ρ θ positive ∈ freeSectorNearGrid T ρ θ H := by
  let p := if positive then freeFermiMomentum ρ else -freeFermiMomentum ρ
  refine Finset.mem_filter.mpr ⟨freeSectorSelectedGridMode_mem T ρ θ positive,
    ⟨positive, freeSectorCharacterMode T θ p, rfl, ?_⟩⟩
  apply (freeSectorCharacterMode_sub_norm_le T H hshape θ p).trans
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hH : H ≤ max 1 H := le_max_right _ _
  have hmax : 0 ≤ max 1 H := zero_le_one.trans (le_max_left _ _)
  have hc : 2 * H ≤ 4 * max 1 H := by linarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc Real.pi_pos.le) hN.le

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The compact density set and
shape bound precede the constants and threshold. The two deleted centers
contribute twice the logarithm of the scale to the near-cell error. -/
def FreeSectorDeletedNearQuadratureStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ H : ℝ,
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
      rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        let U := freeSectorNearGrid T ρ θ H
        let D := freeSectorDeletedCharacterGrid T ρ θ
        (∑ z ∈ U ∩ D, freeSectorLogSymbol ρ z) -
            (∑ z ∈ U, freeSectorCellLogMean T ρ z) ≤ 2 * Real.log (T.scale : ℝ) + C

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The compact density set and
shape bound precede the constants and threshold. The total error on
cells away from both zeros has a uniform upper bound. -/
def FreeSectorDeletedFarQuadratureStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ H : ℝ,
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
      rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        let S := freeSectorCharacterGrid T θ \ freeSectorNearGrid T ρ θ H
        (∑ z ∈ S, freeSectorLogSymbol ρ z) - (∑ z ∈ S, freeSectorCellLogMean T ρ z) ≤ C

/-- The two internal estimates used to bound the deleted product. -/
structure FreeSectorDeletedQuadratureInputs : Prop where
  near : FreeSectorDeletedNearQuadratureStatement
  far : FreeSectorDeletedFarQuadratureStatement

/-- The near- and far-cell estimates give the compact-uniform deleted-product
upper bound by exact integration and addition of their logarithmic errors. -/
theorem freeSectorDeletedGridUpperStatement_of_quadrature
    (inputs : FreeSectorDeletedQuadratureInputs) : FreeSectorDeletedGridUpperStatement := by
  intro K hK H
  obtain ⟨C₁, N₁, h₁⟩ := inputs.near K hK H
  obtain ⟨C₂, N₂, h₂⟩ := inputs.far K hK H
  refine ⟨Real.exp (C₁ + C₂), Real.exp_pos _, max N₁ N₂, ?_⟩
  intro T hN hshape ρ hρ θ
  let G := freeSectorCharacterGrid T θ
  let U := freeSectorNearGrid T ρ θ H
  let S := G \ U
  let D := freeSectorDeletedCharacterGrid T ρ θ
  let l := freeSectorLogSymbol ρ
  let m := freeSectorCellLogMean T ρ
  have hUG : U ⊆ G := Finset.filter_subset _ _
  have hSD : S ⊆ D := by
    intro z hz
    obtain ⟨hzG, hznU⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hzG⟩⟩
    · exact fun h => hznU (h ▸ freeSectorSelectedGridMode_mem_near hshape ρ θ false)
    · exact fun h => hznU (h ▸ freeSectorSelectedGridMode_mem_near hshape ρ θ true)
  have hDG : D ⊆ G := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hD : S ∪ (U ∩ D) = D := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · exact fun h => h.elim (fun h => hSD h) And.right
    · intro hz
      by_cases hu : z ∈ U
      · exact Or.inr ⟨hu, hz⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hDG hz, hu⟩)
  have hd : Disjoint S (U ∩ D) :=
    Finset.disjoint_left.mpr fun _ hz hu => (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp hu).1
  have hsumD : ∑ z ∈ D, l z = (∑ z ∈ S, l z) + ∑ z ∈ U ∩ D, l z := by
    exact (congrArg (fun F : Finset (Circle × Circle) => ∑ z ∈ F, l z) hD).symm.trans
      (Finset.sum_union hd)
  have hsumG : ∑ z ∈ G, m z = (∑ z ∈ S, m z) + ∑ z ∈ U, m z := by
    exact (congrArg (fun F : Finset (Circle × Circle) => ∑ z ∈ F, m z)
      (Finset.sdiff_union_of_subset hUG)).symm.trans (Finset.sum_union Finset.sdiff_disjoint)
  have hnear := h₁ T ((le_max_left _ _).trans hN) hshape ρ hρ θ
  have hfar := h₂ T ((le_max_right _ _).trans hN) hshape ρ hρ θ
  change (∑ z ∈ U ∩ D, l z) - (∑ z ∈ U, m z) ≤ 2 * Real.log (T.scale : ℝ) + C₁ at hnear
  change (∑ z ∈ S, l z) - (∑ z ∈ S, m z) ≤ C₂ at hfar
  have hs : (∑ z ∈ D, l z) - freeSectorVolume T * freeSectorPressure ρ ≤
      2 * Real.log (T.scale : ℝ) + (C₁ + C₂) := by
    rw [← freeSector_sum_cellLogMean T ρ θ]
    change (∑ z ∈ D, l z) - (∑ z ∈ G, m z) ≤ _
    rw [hsumD, hsumG]
    linarith
  by_cases hz : ∃ z ∈ D, freeSectorGridSymbol ρ z = 0
  · obtain ⟨z, hzD, hzero⟩ := hz
    rw [Finset.prod_eq_zero hzD hzero, norm_zero, mul_zero]
    positivity
  · have hnonzero (z : Circle × Circle) (hzD : z ∈ D) : ‖freeSectorGridSymbol ρ z‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (fun he => hz ⟨z, hzD, he⟩)
    have hp : 0 < ∏ z ∈ D, ‖freeSectorGridSymbol ρ z‖ :=
      Finset.prod_pos fun z hzD => (norm_nonneg _).lt_of_ne' (hnonzero z hzD)
    have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    change Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) *
      ‖∏ z ∈ D, freeSectorGridSymbol ρ z‖ ≤ _
    rw [norm_prod, ← Real.exp_log hp, ← Real.exp_add, Real.log_prod hnonzero]
    have hr : Real.exp (2 * Real.log (T.scale : ℝ) + (C₁ + C₂)) =
        Real.exp (C₁ + C₂) * (T.scale : ℝ) ^ 2 := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hscale, sq, mul_comm]
    rw [← hr]
    apply Real.exp_le_exp.mpr
    change -(freeSectorVolume T * freeSectorPressure ρ) + (∑ z ∈ D, l z) ≤ _
    linarith

end

end TiltedIsing.Impl.RG

end
