-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovariancePointwiseZero
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! # Equal-modulus factors for the infrared Gram representation

The factors below split the actual multiplier, including at its zeros
(the proof of Lemma 5.18 [`lem:infrared-covariance`]). No choice of a complex square root is needed.
-/

public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The nonnegative factor of a complex multiplier. -/
@[expose] noncomputable def infraredGramLeft (z : ℂ) : ℂ := Real.sqrt ‖z‖

/-- The phase-carrying factor, with the field inverse convention at zero. -/
@[expose] noncomputable def infraredGramRight (z : ℂ) : ℂ := z / Real.sqrt ‖z‖

/-- Both factors have exactly the required equal modulus. -/
theorem infraredGramFactor_norms (z : ℂ) :
    ‖infraredGramLeft z‖ = Real.sqrt ‖z‖ ∧
      ‖infraredGramRight z‖ = Real.sqrt ‖z‖ := by
  constructor
  · simp [infraredGramLeft, Real.sqrt_nonneg]
  · by_cases hz : z = 0
    · simp [hz, infraredGramRight]
    · have hr : 0 < Real.sqrt ‖z‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)
      rw [infraredGramRight, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, div_eq_iff hr.ne']
      exact (Real.mul_self_sqrt (norm_nonneg z)).symm

/-- Their scalar product is the multiplier itself, even at zeros. -/
theorem infraredGramFactor_inner (z : ℂ) :
    conj (infraredGramLeft z) * infraredGramRight z = z := by
  by_cases hz : z = 0
  · simp [hz, infraredGramLeft, infraredGramRight]
  · have hr : (Real.sqrt ‖z‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr hz)).ne'
    simp only [infraredGramLeft, infraredGramRight, Complex.conj_ofReal]
    field_simp

/-- Measurability of the equal-modulus factors. The phase factor may be
handled measurably without making a continuity assertion at its zeros. -/
theorem infraredGramFactor_measurable :
    Measurable infraredGramLeft ∧ Measurable infraredGramRight := by
  constructor
  · exact Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.comp continuous_norm).measurable
  · exact measurable_id.div
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.comp continuous_norm).measurable)

/-- An integrable multiplier gives two genuine L² factors, for any measure. -/
theorem infraredGramFactor_memLp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {m : α → ℂ} (hm : Integrable m μ) :
    MemLp (fun q => infraredGramLeft (m q)) 2 μ ∧
      MemLp (fun q => infraredGramRight (m q)) 2 μ := by
  have hleft := (infraredGramFactor_measurable.1.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hright := (infraredGramFactor_measurable.2.comp_aemeasurable hm.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  constructor
  · apply (memLp_two_iff_integrable_sq_norm hleft).mpr
    simpa only [Function.comp_def, (infraredGramFactor_norms _).1, Real.sq_sqrt (norm_nonneg _)] using hm.norm
  · apply (memLp_two_iff_integrable_sq_norm hright).mpr
    simpa only [Function.comp_def, (infraredGramFactor_norms _).2, Real.sq_sqrt (norm_nonneg _)] using hm.norm

/-- Plane-wave modulation of an L² factor preserves its squared norm. -/
theorem infraredGram_modulated_memLp {μ : Measure (ℝ × ℝ)}
    {m : ℝ × ℝ → ℂ} (hm : Integrable m μ) (x : ℝ × ℝ) :
    MemLp (fun q => Complex.exp (Complex.I * (momentumPairing q x : ℂ)) *
      infraredGramLeft (m q)) 2 μ ∧
    MemLp (fun q => Complex.exp (Complex.I * (momentumPairing q x : ℂ)) *
      infraredGramRight (m q)) 2 μ := by
  have hp : Continuous (fun q : ℝ × ℝ =>
      Complex.exp (Complex.I * (momentumPairing q x : ℂ))) := by
    unfold momentumPairing
    fun_prop
  have hl := (infraredGramFactor_memLp hm).1
  have hr := (infraredGramFactor_memLp hm).2
  constructor
  · apply (memLp_two_iff_integrable_sq_norm (hp.aestronglyMeasurable.mul hl.aestronglyMeasurable)).mpr
    simpa only [Pi.mul_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      (infraredGramFactor_norms _).1, Real.sq_sqrt (norm_nonneg _)] using hm.norm
  · apply (memLp_two_iff_integrable_sq_norm (hp.aestronglyMeasurable.mul hr.aestronglyMeasurable)).mpr
    simpa only [Pi.mul_apply, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      (infraredGramFactor_norms _).2, Real.sq_sqrt (norm_nonneg _)] using hm.norm

/-- The L² norm of a representative is its squared-modulus integral. -/
theorem infraredGram_toLp_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with q hq
  rw [hq, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Every integrable momentum multiplier has a concrete plane-wave Gram
representation. The bound is the square root of its L¹ norm. Signs of the
modulations take account of Mathlib's conjugate-linear first argument. -/
theorem infraredGram_representation {μ : Measure (ℝ × ℝ)}
    {m : ℝ × ℝ → ℂ} (hm : Integrable m μ) :
    ∃ A B : (ℝ × ℝ) → Lp ℂ 2 μ,
      (∀ x y, (∫ q, m q * Complex.exp
        (Complex.I * (momentumPairing q (x - y) : ℂ)) ∂μ) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 = ∫ q, ‖m q‖ ∂μ) ∧
      (∀ y, ‖B y‖ ^ 2 = ∫ q, ‖m q‖ ∂μ) := by
  let a := fun x q => Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ)) *
    infraredGramLeft (m q)
  let b := fun x q => Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ)) *
    infraredGramRight (m q)
  have ha (x) : MemLp (a x) 2 μ := (infraredGram_modulated_memLp hm (-x)).1
  have hb (x) : MemLp (b x) 2 μ := (infraredGram_modulated_memLp hm (-x)).2
  refine ⟨fun x => (ha x).toLp (a x), fun y => (hb y).toLp (b y), ?_, ?_, ?_⟩
  · intro x y
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(ha x).coeFn_toLp, (hb y).coeFn_toLp] with q hqa hqb
    rw [hqa, hqb]
    rw [RCLike.inner_apply']
    simp only [a, b, map_mul, ← Complex.exp_conj]
    have he : conj (Complex.I * (momentumPairing q (-x) : ℂ)) +
        Complex.I * (momentumPairing q (-y) : ℂ) =
        Complex.I * (momentumPairing q (x - y) : ℂ) := by
      simp [momentumPairing, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    symm
    calc
      _ = (Complex.exp (conj (Complex.I * (momentumPairing q (-x) : ℂ))) *
          Complex.exp (Complex.I * (momentumPairing q (-y) : ℂ))) *
          (conj (infraredGramLeft (m q)) * infraredGramRight (m q)) := by simp only [map_mul]; ring
      _ = _ := by rw [← Complex.exp_add, he, infraredGramFactor_inner]; ring
  · intro x
    rw [infraredGram_toLp_norm_sq]
    simp only [a, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      (infraredGramFactor_norms _).1, Real.sq_sqrt (norm_nonneg _)]
  · intro y
    rw [infraredGram_toLp_norm_sq]
    simp only [b, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      (infraredGramFactor_norms _).2, Real.sq_sqrt (norm_nonneg _)]

end TiltedIsing.Impl.RG
