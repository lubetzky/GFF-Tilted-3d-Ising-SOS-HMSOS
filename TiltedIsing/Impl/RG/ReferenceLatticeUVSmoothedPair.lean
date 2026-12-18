-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVWeightedAllScale

/-! # Weighted smoothing of shell-pair densities -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A product of two antiperiodic shell kernels descends to the period quotient. -/
@[expose] noncomputable def referenceLatticeTorusShellPair
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B → ℂ :=
  Quotient.lift (fun x => referenceLatticeTorusShellImageKernel χ B h ω x *
    referenceLatticeTorusShellImageKernel χ B j ν x) (by
    intro x y hxy
    have hp := QuotientAddGroup.leftRel_apply.mp hxy
    obtain ⟨m, hm⟩ := hp
    have hy : y = x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ)) := by
      change referenceLatticePeriodHom B m = -x + y at hm
      dsimp [referenceLatticePeriodHom] at hm
      rw [hm]
      abel
    rw [hy, referenceLatticeTorusShellImageKernel_add_period,
      referenceLatticeTorusShellImageKernel_add_period]
    have hs : referenceDensityTorusImageSign m ^ 2 = 1 := by
      unfold referenceDensityTorusImageSign
      split_ifs <;> norm_num
    symm
    calc
      _ = referenceDensityTorusImageSign m ^ 2 *
          (referenceLatticeTorusShellImageKernel χ B h ω x *
            referenceLatticeTorusShellImageKernel χ B j ν x) := by ring
      _ = _ := by rw [hs, one_mul])

/-- The descended shell pair is continuous. -/
theorem referenceLatticeTorusShellPair_continuous
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h j : ℤ) (ω ν : Bool) : Continuous (referenceLatticeTorusShellPair χ B h j ω ν) := by
  apply (QuotientAddGroup.isQuotientMap_mk (referenceLatticePeriodSubgroup B)).continuous_iff.mpr
  change Continuous (fun x => referenceLatticeTorusShellImageKernel χ B h ω x *
    referenceLatticeTorusShellImageKernel χ B j ν x)
  exact (referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).mul
      (referenceLatticeTorusShellImageKernel_continuous χ B hB j ν)

/-- The shell-pair norm is the product of the two quotient magnitudes. -/
theorem referenceLatticeTorusShellPair_norm
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) (x : (ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup B) :
    ‖referenceLatticeTorusShellPair χ B h j ω ν x‖ =
      referenceLatticeTorusShellMagnitude χ B h ω x *
      referenceLatticeTorusShellMagnitude χ B j ν x := by
  induction x using Quotient.inductionOn with
  | h x => simp [referenceLatticeTorusShellPair, referenceLatticeTorusShellMagnitude_mk, norm_mul]

/-- Central inversion preserves every shell-pair density on a period quotient. -/
theorem referenceLatticeTorusShellPair_even
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) :
    Function.Even (referenceLatticeTorusShellPair χ B h j ω ν) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    change referenceLatticeTorusShellImageKernel χ B h ω (-x) *
      referenceLatticeTorusShellImageKernel χ B j ν (-x) =
      referenceLatticeTorusShellImageKernel χ B h ω x *
      referenceLatticeTorusShellImageKernel χ B j ν x
    rw [referenceLatticeTorusShellImageKernel_neg, referenceLatticeTorusShellImageKernel_neg,
      neg_mul_neg]

/-- The first moment of a shell pair vanishes on any centrally symmetric
measurable region in the physical plane. -/
theorem referenceLatticeTorusShellPair_firstMoment_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hsym : (fun x : ℝ × ℝ => -x) ⁻¹' S = S)
    (a : (ℝ × ℝ) →L[ℝ] ℂ) :
    (∫ x in S, a x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) = 0 := by
  let f := fun x : ℝ × ℝ => a x * referenceLatticeTorusShellPair χ B h j ω ν
    (QuotientAddGroup.mk x)
  have hb : MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict S)
      (volume.restrict S) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).restrict_preimage hS
    change MeasurePreserving (fun x : ℝ × ℝ => -x)
      (volume.restrict ((fun x : ℝ × ℝ => -x) ⁻¹' S)) (volume.restrict S) at hp
    rwa [hsym] at hp
  have he := hb.integral_comp (measurableEmbedding_neg : MeasurableEmbedding
    (fun x : ℝ × ℝ => -x)) f
  have hf (x : ℝ × ℝ) : f (-x) = -f x := by
    have hp : referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk (-x)) =
        referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x) := by
      change referenceLatticeTorusShellPair χ B h j ω ν (-(QuotientAddGroup.mk x)) = _
      exact referenceLatticeTorusShellPair_even χ B h j ω ν _
    change a (-x) * referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk (-x)) = _
    rw [map_neg, hp, neg_mul]
  simp_rw [hf, integral_neg] at he
  exact neg_eq_self.mp he

/-- Any odd probe has zero integral against an even shell pair on a
centrally symmetric region. -/
theorem referenceLatticeTorusShellPair_oddProbe_zero
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hsym : (fun x : ℝ × ℝ => -x) ⁻¹' S = S)
    (f : (ℝ × ℝ) → ℂ) (hf : Function.Odd f) :
    (∫ x in S, f x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) = 0 := by
  let g := fun x : ℝ × ℝ => f x * referenceLatticeTorusShellPair χ B h j ω ν
    (QuotientAddGroup.mk x)
  have hb : MeasurePreserving (fun x : ℝ × ℝ => -x) (volume.restrict S)
      (volume.restrict S) := by
    have hp := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).restrict_preimage hS
    change MeasurePreserving (fun x : ℝ × ℝ => -x)
      (volume.restrict ((fun x : ℝ × ℝ => -x) ⁻¹' S)) (volume.restrict S) at hp
    rwa [hsym] at hp
  have he := hb.integral_comp (measurableEmbedding_neg : MeasurableEmbedding
    (fun x : ℝ × ℝ => -x)) g
  have hg (x : ℝ × ℝ) : g (-x) = -g x := by
    have hp : referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk (-x)) =
        referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x) := by
      change referenceLatticeTorusShellPair χ B h j ω ν (-(QuotientAddGroup.mk x)) = _
      exact referenceLatticeTorusShellPair_even χ B h j ω ν _
    change f (-x) * referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk (-x)) = _
    rw [hf x, hp, neg_mul]
  simp_rw [hg, integral_neg] at he
  exact neg_eq_self.mp he

/-- Subtracting a linear Taylor term does not change the integral of a probe
against a shell pair. -/
theorem referenceLatticeTorusShellPair_sub_linear_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hsym : (fun x : ℝ × ℝ => -x) ⁻¹' S = S)
    (f : (ℝ × ℝ) → ℂ) (a : (ℝ × ℝ) →L[ℝ] ℂ)
    (hf : IntegrableOn (fun x => f x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S)
    (ha : IntegrableOn (fun x => a x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S) :
    (∫ x in S, (f x - a x) * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) =
      ∫ x in S, f x * referenceLatticeTorusShellPair χ B h j ω ν
        (QuotientAddGroup.mk x) := by
  simp_rw [sub_mul]
  rw [integral_sub hf ha, referenceLatticeTorusShellPair_firstMoment_zero χ B h j ω ν S hS hsym a,
    sub_zero]

/-- The centered shell-pair integral is exactly the second-order Taylor
remainder integral; the zeroth moment is retained explicitly. -/
theorem referenceLatticeTorusShellPair_centered_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hsym : (fun x : ℝ × ℝ => -x) ⁻¹' S = S)
    (f : (ℝ × ℝ) → ℂ) (a : (ℝ × ℝ) →L[ℝ] ℂ)
    (hf : IntegrableOn (fun x => f x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S)
    (hp : IntegrableOn (fun x => referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S)
    (ha : IntegrableOn (fun x => a x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S) :
    (∫ x in S, (f x - f 0 - a x) * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) =
      (∫ x in S, f x * referenceLatticeTorusShellPair χ B h j ω ν
        (QuotientAddGroup.mk x)) - f 0 *
      (∫ x in S, referenceLatticeTorusShellPair χ B h j ω ν
        (QuotientAddGroup.mk x)) := by
  simp_rw [sub_mul]
  have h₁ := integral_sub (hf.sub (hp.const_mul (f 0))) ha
  have h₂ := integral_sub hf (hp.const_mul (f 0))
  simp only [Pi.sub_apply] at h₁ h₂
  rw [h₁, h₂, integral_const_mul,
    referenceLatticeTorusShellPair_firstMoment_zero χ B h j ω ν S hS hsym a, sub_zero]

/-- A bound on the Taylor remainder against a shell pair controls the
centered integral while preserving its zeroth-moment contribution. -/
theorem referenceLatticeTorusShellPair_centered_bound_of_remainder
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h j : ℤ) (ω ν : Bool) (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hsym : (fun x : ℝ × ℝ => -x) ⁻¹' S = S)
    (f : (ℝ × ℝ) → ℂ) (a : (ℝ × ℝ) →L[ℝ] ℂ)
    (hf : IntegrableOn (fun x => f x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S)
    (hp : IntegrableOn (fun x => referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S)
    (ha : IntegrableOn (fun x => a x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) S)
    (C : ℝ) (g : (ℝ × ℝ) → ℝ) (hg : IntegrableOn g S)
    (hbound : ∀ x ∈ S, ‖(f x - f 0 - a x) *
      referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)‖ ≤ C * g x) :
    ‖(∫ x in S, f x * referenceLatticeTorusShellPair χ B h j ω ν
      (QuotientAddGroup.mk x)) - f 0 *
      (∫ x in S, referenceLatticeTorusShellPair χ B h j ω ν
        (QuotientAddGroup.mk x))‖ ≤ C * ∫ x in S, g x := by
  rw [← referenceLatticeTorusShellPair_centered_integral χ B h j ω ν S hS hsym f a hf hp ha]
  have hi : IntegrableOn (fun x => (f x - f 0 - a x) *
      referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)) S := by
    convert (hf.sub (hp.const_mul (f 0))).sub ha using 1
    funext x
    simp only [Pi.sub_apply, sub_mul]
  calc
    _ ≤ ∫ x in S, ‖(f x - f 0 - a x) *
        referenceLatticeTorusShellPair χ B h j ω ν (QuotientAddGroup.mk x)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in S, C * g x := by
      apply integral_mono_ae hi.norm (hg.const_mul C)
      filter_upwards [ae_restrict_mem hS] with x hx
      exact hbound x hx
    _ = _ := integral_const_mul C g

/-- Convolution with a weighted finite measure preserves the compact-shape
shell-pair estimate for any continuous density dominated by that pair. -/
theorem referenceLatticeSmoothedShellPair_compact_weighted_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ h j : ℤ, 0 ≤ h → ∀ ω ν : Bool,
      ∀ (f : ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)) → ℂ),
      Continuous f →
      (∀ x, ‖f x‖ ≤ referenceLatticeTorusShellMagnitude χ (t • B) h ω x *
        referenceLatticeTorusShellMagnitude χ (t • B) j ν x) →
      ∀ (μ : VectorMeasure ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)) ℂ)
        [IsFiniteMeasure μ.variation],
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x ∂
        (referenceLatticeScalarConvolution (t • B) μ
          ((referenceLatticePeriodQuotientMeasure (t • B) hB).withDensityᵥ f)).variation) ≤
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x ∂μ.variation) *
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, C, hκ, hC, hb⟩ :=
    referenceLatticeTorusShellPair_compact_all_scale_weighted_mass_bound χ K hK hdet
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro B hBK t ht hB h j hh ω ν f hf hdom μ hμ
  letI : IsClosed (referenceLatticePeriodSubgroup (t • B) : Set (ℝ × ℝ)) :=
    referenceLatticePeriodSubgroup_isClosed (t • B) hB
  let m := referenceLatticePeriodQuotientMeasure (t • B) hB
  have hfi : Integrable f m :=
    (integrable_norm_iff hf.measurable.aestronglyMeasurable).mp
      (referenceLatticePeriodQuotientMeasure_integrable_continuous (t • B) hB _ hf.norm)
  letI : IsFiniteMeasure (m.withDensityᵥ f).variation := by
    rw [Measure.variation_withDensityᵥ hfi]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖f x‖ₑ ∂m) < ∞ from hfi.2)⟩
  have hw := referenceLatticeQuotientWeight_measurable (t • B) κ
  have hfbound : (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x ∂(m.withDensityᵥ f).variation) ≤
      ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-h)) := by
    rw [Measure.variation_withDensityᵥ hfi, lintegral_withDensity_eq_lintegral_mul₀
      hf.measurable.enorm.aemeasurable hw.aemeasurable]
    calc
      _ ≤ (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x *
          ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) h ω x) *
          ENNReal.ofReal (referenceLatticeTorusShellMagnitude χ (t • B) j ν x) ∂m) := by
        apply lintegral_mono
        intro x
        change ‖f x‖ₑ * _ ≤ _
        rw [← ofReal_norm]
        have H := ENNReal.ofReal_le_ofReal (hdom x)
        have hp : 0 ≤ referenceLatticeTorusShellMagnitude χ (t • B) h ω x := by
          refine Quotient.inductionOn x ?_
          intro y
          rw [referenceLatticeTorusShellMagnitude_mk]
          exact norm_nonneg _
        rw [ENNReal.ofReal_mul hp] at H
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul (le_refl (referenceLatticeQuotientWeight (t • B) κ x)) H (by positivity) (by positivity))
      _ ≤ _ := hb B hBK t ht hB h j hh ω ν
  exact (referenceLatticeScalarConvolution_weightedVariation_le (t • B) hB κ hκ.le μ
    (m.withDensityᵥ f)).trans (mul_le_mul le_rfl hfbound (by positivity) (by positivity))

/-- The actual shell-pair measure obeys the uniform weighted smoothing bound. -/
theorem referenceLatticeSmoothedActualShellPair_compact_weighted_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ B ∈ K, ∀ t : ℝ, 0 < t → ∀ hB : (t • B).det ≠ 0,
      ∀ h j : ℤ, 0 ≤ h → ∀ ω ν : Bool,
      ∀ (μ : VectorMeasure ((ℝ × ℝ) ⧸ referenceLatticePeriodSubgroup (t • B)) ℂ)
        [IsFiniteMeasure μ.variation],
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x ∂
        (referenceLatticeScalarConvolution (t • B) μ
          ((referenceLatticePeriodQuotientMeasure (t • B) hB).withDensityᵥ
            (referenceLatticeTorusShellPair χ (t • B) h j ω ν))).variation) ≤
      (∫⁻ x, referenceLatticeQuotientWeight (t • B) κ x ∂μ.variation) *
        ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-h)) := by
  obtain ⟨κ, C, hκ, hC, H⟩ :=
    referenceLatticeSmoothedShellPair_compact_weighted_bound χ K hK hdet
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro B hBK t ht hB h j hh ω ν μ hμ
  exact H B hBK t ht hB h j hh ω ν _
    (referenceLatticeTorusShellPair_continuous χ (t • B) hB h j ω ν)
    (fun x => (referenceLatticeTorusShellPair_norm χ (t • B) h j ω ν x).le) μ

end TiltedIsing.Impl.RG
