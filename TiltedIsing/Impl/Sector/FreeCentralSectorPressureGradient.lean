-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureSlice
public import TiltedIsing.Impl.Sector.FreeCentralSectorWeightCoordinates

import TiltedIsing.Impl.Sector.FreeCentralSectorTiltCompact
import TiltedIsing.Impl.Transfer.FreeWeightRootClassification
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Log-weight derivatives of the free pressure -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Filter MeasureTheory
open scoped Topology ContDiff

noncomputable section

private def clippedLog (a y : ℝ) : ℝ := Real.log (max a (Real.exp y))

private theorem clippedLog_lipschitz (a : ℝ) : LipschitzWith 1 (clippedLog a) := by
  by_cases h : 0 < a
  · have he : clippedLog a = fun y => max (Real.log a) y := by
      funext y
      by_cases h' : a ≤ Real.exp y
      · rw [clippedLog, max_eq_right h', Real.log_exp, max_eq_right
          ((Real.log_le_iff_le_exp h).mpr h')]
      · have h' := le_of_not_ge h'
        rw [clippedLog, max_eq_left h', max_eq_left ((Real.le_log_iff_exp_le h).mpr h')]
    rw [he]
    exact LipschitzWith.id.const_max _
  · have he : clippedLog a = id := by
      funext y
      rw [clippedLog, max_eq_right ((le_of_not_gt h).trans (Real.exp_pos y).le), Real.log_exp]
      rfl
    rw [he]
    exact LipschitzWith.id

private theorem hasDerivAt_clippedLog {a y : ℝ} (h : a ≠ Real.exp y) :
    HasDerivAt (clippedLog a) (if a < Real.exp y then 1 else 0) y := by
  rcases lt_or_gt_of_ne h with hl | hg
  · rw [ite_eq_left hl]
    apply (hasDerivAt_id y).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Real.continuous_exp).mem_nhds hl] with z hz
    change a < Real.exp z at hz
    change clippedLog a z = z
    rw [clippedLog, max_eq_right hz.le, Real.log_exp]
  · rw [ite_eq_right (not_lt_of_gt hg)]
    apply (hasDerivAt_const y (Real.log a)).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Real.continuous_exp continuous_const).mem_nhds hg] with z hz
    change Real.exp z < a at hz
    exact (by rw [clippedLog, max_eq_left hz.le] : clippedLog a z = Real.log a)

private def angularNorm (b x : ℝ) : ℝ :=
  ‖1 + (b : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖

private theorem continuous_angularNorm (b : ℝ) : Continuous (angularNorm b) := by
  unfold angularNorm
  fun_prop

private theorem angularNorm_sq (b x : ℝ) :
    angularNorm b x ^ 2 = 1 + b ^ 2 + 2 * b * Real.cos x := by
  rw [angularNorm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_eq_norm_sq (Complex.exp _),
    Complex.norm_exp_ofReal_mul_I]
  simp only [Complex.normSq_one, one_pow, mul_one, one_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Complex.conj_re]
  ring

private theorem angularNorm_lt_iff {b α x : ℝ} (hb : 0 < b)
    (hα : α ∈ Ioo 0 Real.pi) (hx : x ∈ Icc (-Real.pi) Real.pi) :
    angularNorm b x < angularNorm b α ↔ α < |x| := by
  have h₁ : angularNorm b x < angularNorm b α ↔
      angularNorm b x ^ 2 < angularNorm b α ^ 2 := by
    have hh (t : ℝ) : 0 ≤ angularNorm b t := norm_nonneg _
    constructor <;> intro h <;> nlinarith [hh x, hh α]
  rw [h₁, angularNorm_sq, angularNorm_sq]
  have ha : |x| ∈ Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hcos := (Real.strictAntiOn_cos.lt_iff_gt ha ⟨hα.1.le, hα.2.le⟩)
  rw [Real.cos_abs] at hcos
  exact (show 1 + b ^ 2 + 2 * b * Real.cos x < 1 + b ^ 2 + 2 * b * Real.cos α ↔
      Real.cos x < Real.cos α by
        rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (by positivity)]).trans hcos

private theorem angularNorm_eq_iff {b α x : ℝ} (hb : 0 < b)
    (hα : α ∈ Ioo 0 Real.pi) (hx : x ∈ Icc (-Real.pi) Real.pi) :
    angularNorm b x = angularNorm b α ↔ |x| = α := by
  have ha : |x| ∈ Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hc : Real.cos x = Real.cos α ↔ |x| = α := by
    rw [← Real.cos_abs x]
    exact Real.strictAntiOn_cos.injOn.eq_iff ha ⟨hα.1.le, hα.2.le⟩
  have hn (z : ℝ) : 0 ≤ angularNorm b z := norm_nonneg _
  constructor
  · intro h
    apply hc.mp
    have hh := congrArg (fun a : ℝ => a ^ 2) h
    rw [angularNorm_sq, angularNorm_sq] at hh
    nlinarith
  · intro h
    have hh := hc.mpr h
    have he : angularNorm b x ^ 2 = angularNorm b α ^ 2 := by
      rw [angularNorm_sq, angularNorm_sq, hh]
    nlinarith [hn x, hn α]

private theorem integral_indicator_angular {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) :
    (∫ x in Icc (-Real.pi) Real.pi, (if α < |x| then (1 : ℝ) else 0)) =
      2 * (Real.pi - α) := by
  let I := Icc (-Real.pi) Real.pi
  let L := Ico (-Real.pi) (-α)
  let R := Ioc α Real.pi
  have hLR : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := hx.2
    have hy' := hy.1
    linarith [hα.1]
  have hL : MeasurableSet L := measurableSet_Ico
  have hR : MeasurableSet R := measurableSet_Ioc
  have hsub : L ∪ R ⊆ I := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.1, by linarith [hx.2, hα.1, Real.pi_pos]⟩
    · exact ⟨by linarith [hx.1, hα.1, Real.pi_pos], hx.2⟩
  have hs : (fun x : ℝ => if α < |x| then (1 : ℝ) else 0) =ᵐ[volume.restrict I]
      (L ∪ R).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    have he : x ∈ L ∪ R ↔ α < |x| := by
      change (-Real.pi ≤ x ∧ x < -α) ∨ (α < x ∧ x ≤ Real.pi) ↔ α < |x|
      rw [lt_abs]
      exact ⟨fun h => h.elim (fun h => Or.inr (by linarith [h.2]))
        (fun h => Or.inl h.1), fun h => h.elim (fun h => Or.inr ⟨h, hx.2⟩)
          (fun h => Or.inl ⟨hx.1, by linarith⟩)⟩
    simp only [Set.indicator, he]
  change (∫ x in I, if α < |x| then (1 : ℝ) else 0) = _
  rw [integral_congr_ae hs, integral_indicator (hL.union hR), Measure.restrict_restrict
    (hL.union hR), Set.inter_eq_left.mpr hsub,
    setIntegral_union (f := fun _ => (1 : ℝ)) hLR hR
      (integrableOn_const (measure_Ico_lt_top (μ := volume) (a := -Real.pi) (b := -α)).ne)
      (integrableOn_const (measure_Ioc_lt_top (μ := volume) (a := α) (b := Real.pi)).ne),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [Real.volume_real_Ico_of_le (by linarith [hα.2]),
    Real.volume_real_Ioc_of_le hα.2.le]
  ring

private def pressureSlice (b y : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in Icc (-Real.pi) Real.pi, clippedLog (angularNorm b x) y

private theorem hasDerivAt_pressureSlice {b α y : ℝ} (hb : 0 < b)
    (hα : α ∈ Ioo 0 Real.pi) (hy : angularNorm b α = Real.exp y) :
    HasDerivAt (pressureSlice b) ((Real.pi - α) / Real.pi) y := by
  let I := Icc (-Real.pi) Real.pi
  let μ := (volume : Measure ℝ).restrict I
  let F (z x : ℝ) := clippedLog (angularNorm b x) z
  let D (x : ℝ) := if angularNorm b x < Real.exp y then (1 : ℝ) else 0
  have hcont (z : ℝ) : Continuous (F z) := by
    apply Continuous.log ((continuous_angularNorm b).max continuous_const)
    intro x
    exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
  have hD : AEStronglyMeasurable D μ :=
    ((measurable_const.indicator (measurableSet_lt (continuous_angularNorm b).measurable
      measurable_const)) : Measurable D).aestronglyMeasurable
  have hdiff : ∀ᵐ x ∂μ, HasDerivAt (F · x) (D x) y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, μ.ae_ne α,
      μ.ae_ne (-α)] with x hx h₁ h₂
    apply hasDerivAt_clippedLog
    intro h
    have he := (angularNorm_eq_iff hb hα hx).mp (h.trans hy.symm)
    rcases abs_choice x with h' | h'
    · exact h₁ (h'.symm.trans he)
    · exact h₂ (by linarith)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := μ) (F := F) (F' := D) (x₀ := y) (s := univ) (bound := fun _ : ℝ => 1)
    univ_mem (Filter.Eventually.of_forall fun z => (hcont z).aestronglyMeasurable)
    ((hcont y).continuousOn.integrableOn_compact isCompact_Icc) hD
    (Filter.Eventually.of_forall fun x => by
      have hOne : Real.nnabs (1 : ℝ) = 1 := by ext; norm_num
      rw [hOne]
      exact (clippedLog_lipschitz (angularNorm b x)).lipschitzOnWith)
    (integrable_const _) hdiff).2
  have hInt : (∫ x, D x ∂μ) = 2 * (Real.pi - α) := by
    rw [← integral_indicator_angular hα]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    simp only [D, ← hy, angularNorm_lt_iff hb hα hx]
  rw [hInt] at h
  have he : (Real.pi - α) / Real.pi = (2 * Real.pi)⁻¹ * (2 * (Real.pi - α)) := by
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact h.const_mul _

private theorem angularNorm_of_zero {b c α β : ℝ} (hc : 0 < c)
    (h : 1 + (b : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
      (c : ℂ) * Complex.exp ((β : ℂ) * Complex.I) = 0) : angularNorm b α = c := by
  have he := eq_neg_of_add_eq_zero_left h
  rw [angularNorm, he, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The bulk pressure in log-weight coordinates, in the gauge where
the constant coefficient is one. -/
def freeSectorLogWeightPressure (s : ℝ × ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in Icc (-Real.pi) Real.pi,
    Real.log (max ‖1 + (Real.exp s.1 : ℂ) * Complex.exp ((x : ℂ) * Complex.I)‖ (Real.exp s.2))

/-- The log-weight pressure agrees with the existing density pressure
whenever the coefficients are matched. -/
theorem freeSectorLogWeightPressure_eq (ρ : OpenDensitySimplex) (s : ℝ × ℝ)
    (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    freeSectorLogWeightPressure s = freeSectorPressure ρ := by
  rw [freeSectorLogWeightPressure, freeSectorPressure_eq_secondSlice ρ]
  rw [h₁, h₂]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. At each matched liquid density,
the derivative in the second logarithmic weight is the corresponding
free orientation density. -/
theorem freeSectorLogWeightPressure_hasDerivAt_snd (ρ : OpenDensitySimplex)
    (s : ℝ × ℝ) (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    HasDerivAt (fun y => freeSectorLogWeightPressure (s.1, y)) (ρ.1 2) s.2 := by
  let α := (freeFermiMomentum ρ).1
  have hα : α ∈ Ioo 0 Real.pi := (Transfer.freeFermiMomentum_ranges ρ).1
  have hc := angularNorm_of_zero (Transfer.freeWeights_positive ρ 2)
    (freeDispersion_freeWeights_zero ρ)
  have hh := hasDerivAt_pressureSlice (y := s.2) (Real.exp_pos s.1) hα (by rwa [h₁, h₂])
  have he : (Real.pi - α) / Real.pi = ρ.1 2 := by
    change (Real.pi - Real.pi * (1 - ρ.1 2)) / Real.pi = _
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at hh
  exact hh

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. At each matched liquid density,
the derivative in the first logarithmic weight is the corresponding
free orientation density. -/
theorem freeSectorLogWeightPressure_hasDerivAt_fst (ρ : OpenDensitySimplex)
    (s : ℝ × ℝ) (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    HasDerivAt (fun x => freeSectorLogWeightPressure (x, s.2)) (ρ.1 1) s.1 := by
  let α := -(freeFermiMomentum ρ).2
  have hb := (Transfer.freeFermiMomentum_ranges ρ).2
  have hα : α ∈ Ioo 0 Real.pi := ⟨neg_pos.mpr hb.2, neg_lt.mpr hb.1⟩
  have hz : freeDispersion (freeWeights ρ) (-freeFermiMomentum ρ) = 0 :=
    (Transfer.freeDispersion_prescribed_zeros ρ).2
  have hzero : 1 + (freeWeights ρ 2 : ℂ) * Complex.exp ((α : ℂ) * Complex.I) +
      (freeWeights ρ 1 : ℂ) *
        Complex.exp (((-freeFermiMomentum ρ).1 : ℂ) * Complex.I) = 0 := by
    rw [add_right_comm]
    exact hz
  have hc := angularNorm_of_zero (Transfer.freeWeights_positive ρ 1) hzero
  have hh := hasDerivAt_pressureSlice (y := s.1) (Real.exp_pos s.2) hα (by rwa [h₂, h₁])
  have he : (Real.pi - α) / Real.pi = ρ.1 1 := by
    change (Real.pi - -(-Real.pi * (1 - ρ.1 1))) / Real.pi = _
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  let U := (fun x : ℝ => (Real.exp x, Real.exp s.2)) ⁻¹' freeSectorLiquidPairDomain
  have hU : IsOpen U := isOpen_freeSectorLiquidPairDomain.preimage (by fun_prop)
  have hs : s.1 ∈ U := by
    change (Real.exp s.1, Real.exp s.2) ∈ freeSectorLiquidPairDomain
    rw [h₁, h₂]
    obtain ⟨ha, hb, hc⟩ := freeSectorWeights_triangle ρ
    exact ⟨Transfer.freeWeights_positive ρ 1, Transfer.freeWeights_positive ρ 2, ha, hb, hc⟩
  filter_upwards [hU.mem_nhds hs] with x hx
  let p : ↥freeSectorLiquidPairDomain := ⟨(Real.exp x, Real.exp s.2), hx⟩
  let ρ' := freeSectorLiquidPairDensity p
  have hw := freeSectorLiquidPairDensity_weights p
  have hbx : freeWeights ρ' 1 = Real.exp x := congrFun hw 1
  have hcx : freeWeights ρ' 2 = Real.exp s.2 := congrFun hw 2
  rw [freeSectorLogWeightPressure_eq ρ' (x, s.2) hbx.symm hcx.symm,
    freeSectorPressure_eq_firstSlice ρ', hbx, hcx]
  rfl

/-- Logarithmic weights in the open liquid triangle. -/
def freeSectorLogWeightLiquidDomain : Set (ℝ × ℝ) :=
  (fun s : ℝ × ℝ => (Real.exp s.1, Real.exp s.2)) ⁻¹' freeSectorLiquidPairDomain

/-- The liquid region is open in logarithmic coordinates. -/
theorem isOpen_freeSectorLogWeightLiquidDomain : IsOpen freeSectorLogWeightLiquidDomain :=
  isOpen_freeSectorLiquidPairDomain.preimage (by fun_prop)

/-- The cosine of the positive node angle in a momentum slice whose
coefficient is `b` and whose deleted coefficient is `c`. -/
def freeSectorNodeCos (b c : ℝ) : ℝ := (c ^ 2 - 1 - b ^ 2) / (2 * b)

private theorem nodeCos_eq_of_angularNorm {b c α : ℝ} (hb : 0 < b)
    (h : angularNorm b α = c) : freeSectorNodeCos b c = Real.cos α := by
  rw [freeSectorNodeCos, div_eq_iff (by positivity : 2 * b ≠ 0), ← h, angularNorm_sq]
  ring

/-- The two free orientation densities in log-weight coordinates. -/
def freeSectorLogWeightGradient (s : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.pi - Real.arccos (freeSectorNodeCos (Real.exp s.2) (Real.exp s.1))) / Real.pi,
   (Real.pi - Real.arccos (freeSectorNodeCos (Real.exp s.1) (Real.exp s.2))) / Real.pi)

/-- The cosines used in the logarithmic gradient are the cosines of the
two prescribed positive angular cutoffs. -/
theorem freeSectorLogWeight_nodeCos (ρ : OpenDensitySimplex) (s : ℝ × ℝ)
    (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    freeSectorNodeCos (Real.exp s.2) (Real.exp s.1) = Real.cos (-(freeFermiMomentum ρ).2) ∧
      freeSectorNodeCos (Real.exp s.1) (Real.exp s.2) = Real.cos (freeFermiMomentum ρ).1 := by
  rw [h₁, h₂]
  have hzero : 1 + (freeWeights ρ 2 : ℂ) * Complex.exp
      (((-(freeFermiMomentum ρ).2 : ℝ) : ℂ) * Complex.I) +
      (freeWeights ρ 1 : ℂ) * Complex.exp (((-freeFermiMomentum ρ).1 : ℂ) * Complex.I) = 0 := by
    rw [add_right_comm]
    exact (Transfer.freeDispersion_prescribed_zeros ρ).2
  exact ⟨nodeCos_eq_of_angularNorm (Transfer.freeWeights_positive ρ 2)
    (angularNorm_of_zero (Transfer.freeWeights_positive ρ 1) hzero),
    nodeCos_eq_of_angularNorm (Transfer.freeWeights_positive ρ 1)
      (angularNorm_of_zero (Transfer.freeWeights_positive ρ 2) (freeDispersion_freeWeights_zero ρ))⟩

/-- The explicit log-weight gradient returns the matched density coordinates. -/
theorem freeSectorLogWeightGradient_eq (ρ : OpenDensitySimplex) (s : ℝ × ℝ)
    (h₁ : Real.exp s.1 = freeWeights ρ 1) (h₂ : Real.exp s.2 = freeWeights ρ 2) :
    freeSectorLogWeightGradient s = (ρ.1 1, ρ.1 2) := by
  obtain ⟨hc₁, hc₂⟩ := freeSectorLogWeight_nodeCos ρ s h₁ h₂
  obtain ⟨hx, hy⟩ := Transfer.freeFermiMomentum_ranges ρ
  rw [freeSectorLogWeightGradient, hc₁, hc₂,
    Real.arccos_cos (by linarith [hy.2]) (by linarith [hy.1]),
    Real.arccos_cos hx.1.le hx.2.le]
  apply Prod.ext
  · change (Real.pi - -(-Real.pi * (1 - ρ.1 1))) / Real.pi = ρ.1 1
    field_simp [Real.pi_ne_zero]
    ring
  · change (Real.pi - Real.pi * (1 - ρ.1 2)) / Real.pi = ρ.1 2
    field_simp [Real.pi_ne_zero]
    ring

/-- Every point in the liquid log-weight domain has matched density coordinates. -/
theorem freeSector_exists_logWeightDensity (s : ℝ × ℝ) (hs : s ∈ freeSectorLogWeightLiquidDomain) :
    ∃ ρ : OpenDensitySimplex, Real.exp s.1 = freeWeights ρ 1 ∧
      Real.exp s.2 = freeWeights ρ 2 := by
  let p : ↥freeSectorLiquidPairDomain := ⟨(Real.exp s.1, Real.exp s.2), hs⟩
  have h := freeSectorLiquidPairDensity_weights p
  exact ⟨freeSectorLiquidPairDensity p, (congrFun h 1).symm, (congrFun h 2).symm⟩

/-- The two node cosines are strictly between the endpoints of the
arccosine interval throughout the liquid log-weight domain. -/
theorem freeSectorLogWeight_nodeCos_mem (s : ℝ × ℝ) (hs : s ∈ freeSectorLogWeightLiquidDomain) :
    freeSectorNodeCos (Real.exp s.2) (Real.exp s.1) ∈ Ioo (-1 : ℝ) 1 ∧
      freeSectorNodeCos (Real.exp s.1) (Real.exp s.2) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨ρ, h₁, h₂⟩ := freeSector_exists_logWeightDensity s hs
  obtain ⟨hc₁, hc₂⟩ := freeSectorLogWeight_nodeCos ρ s h₁ h₂
  obtain ⟨hx, hy⟩ := Transfer.freeFermiMomentum_ranges ρ
  have h (α : ℝ) (ha : 0 < α) (hb : α < Real.pi) : Real.cos α ∈ Ioo (-1 : ℝ) 1 := by
    have hl := Real.cos_lt_cos_of_nonneg_of_le_pi ha.le le_rfl hb
    have hr := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hb.le ha
    exact mem_Ioo.mpr (by simpa only [Real.cos_pi, Real.cos_zero] using And.intro hl hr)
  rw [hc₁, hc₂]
  exact ⟨h _ (by linarith [hy.2]) (by linarith [hy.1]), h _ hx.1 hx.2⟩

/-- The explicit density gradient is smooth in the open liquid region. -/
theorem freeSectorLogWeightGradient_contDiffAt (s : ℝ × ℝ)
    (hs : s ∈ freeSectorLogWeightLiquidDomain) {n : ℕ∞ω} :
    ContDiffAt ℝ n freeSectorLogWeightGradient s := by
  obtain ⟨h₁, h₂⟩ := freeSectorLogWeight_nodeCos_mem s hs
  have hc₁ : ContDiffAt ℝ n
      (fun t : ℝ × ℝ => freeSectorNodeCos (Real.exp t.2) (Real.exp t.1)) s := by
    unfold freeSectorNodeCos
    exact (by fun_prop : ContDiffAt ℝ n
      (fun t : ℝ × ℝ => Real.exp t.1 ^ 2 - 1 - Real.exp t.2 ^ 2) s).div
      (by fun_prop) (by positivity)
  have hc₂ : ContDiffAt ℝ n
      (fun t : ℝ × ℝ => freeSectorNodeCos (Real.exp t.1) (Real.exp t.2)) s := by
    unfold freeSectorNodeCos
    exact (by fun_prop : ContDiffAt ℝ n
      (fun t : ℝ × ℝ => Real.exp t.2 ^ 2 - 1 - Real.exp t.1 ^ 2) s).div
      (by fun_prop) (by positivity)
  exact ((contDiffAt_const.sub ((Real.contDiffAt_arccos h₁.1.ne' h₁.2.ne).comp s hc₁)).div
    contDiffAt_const Real.pi_ne_zero).prodMk
    ((contDiffAt_const.sub ((Real.contDiffAt_arccos h₂.1.ne' h₂.2.ne).comp s hc₂)).div
      contDiffAt_const Real.pi_ne_zero)

/-- The derivative map pairing the pressure gradient with a log-weight increment. -/
def freeSectorLogWeightPressureDerivative (s : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (freeSectorLogWeightGradient s).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (freeSectorLogWeightGradient s).2 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The pressure derivative at any
liquid pair is the pairing with its matched nonconstant orientation
densities. Continuous partial derivatives give the full derivative by
the mean value theorem on two coordinate segments inside the liquid region. -/
theorem freeSectorLogWeightPressure_hasFDerivAt (s : ℝ × ℝ)
    (hs : s ∈ freeSectorLogWeightLiquidDomain) :
    HasFDerivAt freeSectorLogWeightPressure (freeSectorLogWeightPressureDerivative s) s := by
  let U := freeSectorLogWeightLiquidDomain
  let p := freeSectorLogWeightPressure
  let g := freeSectorLogWeightGradient
  have hpart (v : ℝ × ℝ) (hv : v ∈ U) :
      HasDerivAt (fun x => p (x, v.2)) (g v).1 v.1 ∧
        HasDerivAt (fun y => p (v.1, y)) (g v).2 v.2 := by
    obtain ⟨ρ, h₁, h₂⟩ := freeSector_exists_logWeightDensity v hv
    change HasDerivAt (fun x => p (x, v.2)) (freeSectorLogWeightGradient v).1 v.1 ∧
      HasDerivAt (fun y => p (v.1, y)) (freeSectorLogWeightGradient v).2 v.2
    rw [freeSectorLogWeightGradient_eq ρ v h₁ h₂]
    exact ⟨freeSectorLogWeightPressure_hasDerivAt_fst ρ v h₁ h₂,
      freeSectorLogWeightPressure_hasDerivAt_snd ρ v h₁ h₂⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hg : ContinuousAt g s := (freeSectorLogWeightGradient_contDiffAt s hs (n := 0)).continuousAt
  have hU : ∀ᶠ v in 𝓝 s, v ∈ U := isOpen_freeSectorLogWeightLiquidDomain.mem_nhds hs
  have hnear : ∀ᶠ v in 𝓝 s, v ∈ U ∧ dist (g v) (g s) < ε / 2 :=
    hU.and (hg (Metric.ball_mem_nhds _ (by positivity)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds s hr] with v hv
  have hv' := hv
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hv'
  have hfst (x : ℝ) (hx : x ∈ Metric.ball s.1 r) :
      (x, v.2) ∈ U ∧ dist (g (x, v.2)) (g s) < ε / 2 :=
    hball (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨hx, hv'.2⟩)
  have hsnd (y : ℝ) (hy : y ∈ Metric.ball s.2 r) :
      (s.1, y) ∈ U ∧ dist (g (s.1, y)) (g s) < ε / 2 :=
    hball (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr, hy⟩)
  let p₁ (x : ℝ) := p (x, v.2) - (g s).1 * (x - s.1)
  let p₂ (y : ℝ) := p (s.1, y) - (g s).2 * (y - s.2)
  have h₁ (x : ℝ) (hx : x ∈ Metric.ball s.1 r) :
      HasDerivAt p₁ ((g (x, v.2)).1 - (g s).1) x := by
    have hi : HasDerivAt (fun a => (g s).1 * (a - s.1)) (g s).1 x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).sub_const s.1).const_mul (g s).1
    exact ((hpart (x, v.2) (hfst x hx).1).1.sub hi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have h₂ (y : ℝ) (hy : y ∈ Metric.ball s.2 r) :
      HasDerivAt p₂ ((g (s.1, y)).2 - (g s).2) y := by
    have hi : HasDerivAt (fun a => (g s).2 * (a - s.2)) (g s).2 y := by
      simpa only [mul_one] using ((hasDerivAt_id' y).sub_const s.2).const_mul (g s).2
    exact ((hpart (s.1, y) (hsnd y hy).1).2.sub hi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hb₁ : ‖p₁ v.1 - p₁ s.1‖ ≤ (ε / 2) * ‖(v - s).1‖ := by
    apply (convex_ball _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (h₁ x hx).hasDerivWithinAt) _
      (Metric.mem_ball_self hr) hv'.1
    intro x hx
    rw [← dist_eq_norm]
    exact ((le_max_left _ _).trans_eq Prod.dist_eq.symm).trans (hfst x hx).2.le
  have hb₂ : ‖p₂ v.2 - p₂ s.2‖ ≤ (ε / 2) * ‖(v - s).2‖ := by
    apply (convex_ball _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (h₂ y hy).hasDerivWithinAt) _
      (Metric.mem_ball_self hr) hv'.2
    intro y hy
    rw [← dist_eq_norm]
    exact ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans (hsnd y hy).2.le
  have he : p v - p s - freeSectorLogWeightPressureDerivative s (v - s) =
      (p₁ v.1 - p₁ s.1) + (p₂ v.2 - p₂ s.2) := by
    change p v - p s - ((g s).1 * (v.1 - s.1) + (g s).2 * (v.2 - s.2)) = _
    simp only [p₁, p₂, sub_self, mul_zero, sub_zero, Prod.mk.eta]
    ring
  change ‖p v - p s - freeSectorLogWeightPressureDerivative s (v - s)‖ ≤ ε * ‖v - s‖
  rw [he]
  calc
    _ ≤ ‖p₁ v.1 - p₁ s.1‖ + ‖p₂ v.2 - p₂ s.2‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖v - s‖ + (ε / 2) * ‖v - s‖ :=
      add_le_add (hb₁.trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (by positivity)))
        (hb₂.trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (by positivity)))
    _ = _ := by ring

/-- The free pressure is three times continuously differentiable on the
liquid log-weight domain, so its third derivative is bounded on compact subsets. -/
theorem freeSectorLogWeightPressure_contDiffOn :
    ContDiffOn ℝ 3 freeSectorLogWeightPressure freeSectorLogWeightLiquidDomain := by
  rw [show (3 : ℕ∞ω) = 2 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen
    isOpen_freeSectorLogWeightLiquidDomain]
  refine ⟨fun s hs => (freeSectorLogWeightPressure_hasFDerivAt s hs).differentiableAt.differentiableWithinAt,
    fun h => by norm_num at h, ?_⟩
  have hderiv : ContDiffOn ℝ 2 freeSectorLogWeightPressureDerivative freeSectorLogWeightLiquidDomain := by
    intro s hs
    have hg := freeSectorLogWeightGradient_contDiffAt s hs (n := 2)
    exact ((hg.fst.smul contDiffAt_const).add (hg.snd.smul contDiffAt_const)).contDiffWithinAt
  exact hderiv.congr fun s hs => (freeSectorLogWeightPressure_hasFDerivAt s hs).fderiv

end

end TiltedIsing.Impl.RG

end
