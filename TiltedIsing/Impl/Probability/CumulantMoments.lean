-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.CumulantPartitions
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! # Moment–cumulant inversion for real laws -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology ProbabilityTheory NNReal
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Probability

/-- The partition coefficient in the real and complex observable cumulants. -/
@[expose] noncomputable def cumulantWeight (k : ℕ) : ℝ :=
  (-1) ^ (k - 1) * (Nat.factorial (k - 1) : ℝ)

/-- The labelled moment-partition cumulant polynomial. -/
@[expose] noncomputable def cumulantPolynomial (moment : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ π : {π // IsCoefficientRgSetPartition (m := n) π},
    cumulantWeight π.val.card * ∏ B ∈ π.val, moment B.card

/-- The scalar cumulant of order `n` in the project's moment-partition convention. -/
@[expose] noncomputable def realCumulant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (n : ℕ) : ℝ :=
  cumulantPolynomial (fun j => ∫ x, X x ^ j ∂P) n

private theorem log_derivative_one (k : ℕ) (hk : 0 < k) :
    iteratedDeriv k Real.log 1 = cumulantWeight k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : deriv Real.log =ᶠ[𝓝 (1 : ℝ)] Inv.inv := by
    filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with x hx
    exact (Real.hasDerivAt_log hx).deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq, iteratedDeriv_eq_iterate, iter_deriv_inv]
  simp [cumulantWeight]

private theorem log_derivative_eq_cumulantPolynomial {f : ℝ → ℝ} {n : ℕ} (hn : 0 < n)
    (hf : ContDiffAt ℝ ∞ f 0) (hf0 : f 0 = 1) :
    iteratedDeriv n (Real.log ∘ f) 0 = cumulantPolynomial (fun k => iteratedDeriv k f 0) n := by
  have hlog : ContDiffAt ℝ ∞ Real.log (f 0) := Real.contDiffAt_log.mpr (by rw [hf0]; norm_num)
  rw [iteratedDeriv_scomp_eq_sum_orderedFinpartition hlog hf (by simp)]
  unfold cumulantPolynomial
  rw [← sum_orderedFinpartition_eq_setPartition n cumulantWeight (fun k => iteratedDeriv k f 0)]
  apply Finset.sum_congr rfl
  intro c _
  rw [hf0, log_derivative_one _ (c.length_pos hn), smul_eq_mul, mul_comm]

private noncomputable def momentJet (moment : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (moment j / j.factorial) * x ^ j

private theorem contDiff_momentJet (moment : ℕ → ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (momentJet moment n) := by
  unfold momentJet
  fun_prop

private theorem momentJet_derivative (moment : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n) :
    iteratedDeriv j (momentJet moment n) 0 = moment j := by
  classical
  unfold momentJet
  rw [iteratedDeriv_fun_sum (fun i _ => by fun_prop)]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range_succ_iff.mpr hj)]
  · simp [Nat.factorial_ne_zero]
  · intro b _ hb
    simp [Ne.symm hb]

/-- The moment–cumulant formula, for an arbitrary finite jet of moments with zeroth moment one.
The logarithm in the proof is applied locally to a polynomial with these derivatives. -/
theorem moment_eq_sum_cumulantPolynomial (moment : ℕ → ℝ) (h0 : moment 0 = 1) (n : ℕ) :
    moment n = ∑ c : OrderedFinpartition n, ∏ j, cumulantPolynomial moment (c.partSize j) := by
  let f := momentJet moment n
  have hf : ContDiff ℝ ∞ f := contDiff_momentJet moment n
  have hf0 : f 0 = 1 := by
    simpa only [iteratedDeriv_zero, Function.comp_apply, id_eq, h0] using
      (momentJet_derivative moment (Nat.zero_le n))
  have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f x :=
    hf.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f 0), 0 < y by
      rw [hf0]; exact isOpen_Ioi.mem_nhds zero_lt_one)
  have he : Real.exp ∘ (Real.log ∘ f) =ᶠ[𝓝 (0 : ℝ)] f :=
    hpos.mono fun x hx => Real.exp_log hx
  have hcont : ContDiffAt ℝ ∞ (Real.log ∘ f) 0 :=
    (Real.contDiffAt_log.mpr (by rw [hf0]; norm_num)).comp 0 hf.contDiffAt
  rw [← momentJet_derivative moment le_rfl, ← he.iteratedDeriv_eq,
    iteratedDeriv_scomp_eq_sum_orderedFinpartition Real.contDiff_exp.contDiffAt hcont (by simp)]
  apply Finset.sum_congr rfl
  intro c _
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  simp only [Function.comp_apply, hf0, Real.log_one, Real.exp_zero, smul_eq_mul, mul_one]
  apply Finset.prod_congr rfl
  intro j _
  rw [log_derivative_eq_cumulantPolynomial (c.partSize_pos j) hf.contDiffAt hf0]
  unfold cumulantPolynomial
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  apply Finset.prod_congr rfl
  intro B _
  apply momentJet_derivative
  exact (Finset.card_le_univ B).trans (by simpa using c.partSize_le j)

private theorem realCumulant_eq_mgf_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X P))
    {k : ℕ} (hk : 0 < k) :
    realCumulant P X k = iteratedDeriv k (cgf X P) 0 := by
  have hmgf : ContDiffAt ℝ ∞ (mgf X P) 0 := (analyticAt_mgf hX).contDiffAt
  change _ = iteratedDeriv k (Real.log ∘ mgf X P) 0
  rw [log_derivative_eq_cumulantPolynomial hk hmgf (by simp)]
  simp_rw [iteratedDeriv_mgf_zero hX]
  rfl

private theorem gaussian_cgf (a : ℝ) (V : ℝ≥0) :
    cgf id (gaussianReal a V) = fun t => a * t + (V : ℝ) / 2 * t ^ 2 := by
  ext t
  rw [cgf, mgf_id_gaussianReal, Real.log_exp]
  ring

private theorem gaussian_cumulant {a : ℝ} {V : ℝ≥0} {n : ℕ} (hn : 0 < n) :
    realCumulant (gaussianReal a V) id n = if n = 1 then a else if n = 2 then (V : ℝ) else 0 := by
  rw [realCumulant_eq_mgf_log (by rw [integrableExpSet_id_gaussianReal]; simp) hn, gaussian_cgf,
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
  by_cases h1 : n = 1
  · subst n
    norm_num
  · by_cases h2 : n = 2
    · subst n
      norm_num
    · simp [h1, h2]

private theorem cumulant_one_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (n : ℕ) (hn : n = 1 ∨ n = 2) :
    realCumulant P X n =
      if n = 1 then ∫ x, X x ∂P else (∫ x, X x ^ 2 ∂P) - (∫ x, X x ∂P) ^ 2 := by
  let moment := fun j => ∫ x, X x ^ j ∂P
  let f := momentJet moment 2
  have hf : ContDiff ℝ ∞ f := contDiff_momentJet moment 2
  -- Only positive-order derivatives enter the cumulants.
  let g := fun x => f x + (1 - f 0)
  have hg : ContDiff ℝ ∞ g := hf.add contDiff_const
  have hg0 : g 0 = 1 := by dsimp [g]; ring
  have hd (j : ℕ) (hj : 0 < j) (hjn : j ≤ 2) : iteratedDeriv j g 0 = moment j := by
    have hf' : ContDiffAt ℝ j f 0 := hf.contDiffAt.of_le (by simp)
    rw [iteratedDeriv_fun_add hf' contDiffAt_const, iteratedDeriv_const, ite_eq_right hj.ne', add_zero]
    exact momentJet_derivative moment hjn
  have he : realCumulant P X n = iteratedDeriv n (Real.log ∘ g) 0 := by
    have hn0 : 0 < n := by omega
    rw [log_derivative_eq_cumulantPolynomial hn0 hg.contDiffAt hg0]
    unfold realCumulant cumulantPolynomial
    apply Finset.sum_congr rfl
    intro π _
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    exact (hd _ (Finset.card_pos.mpr (π.property.1 B hB))
      ((Finset.card_le_univ B).trans (by simpa using (show n ≤ 2 by omega)))).symm
  rw [he]
  have hlog : ∀ (k : ℕ), ContDiffAt ℝ k Real.log (g 0) := fun k =>
    Real.contDiffAt_log.mpr (by rw [hg0]; norm_num)
  rcases hn with rfl | rfl
  · rw [iteratedDeriv_one,
      ((Real.hasDerivAt_log (show g 0 ≠ 0 by rw [hg0]; norm_num)).comp 0
        (hg.differentiable (by simp) 0).hasDerivAt).deriv, hg0]
    simpa only [inv_one, one_mul, ite_true, iteratedDeriv_one, moment, pow_one] using
      (hd 1 (by decide) (by decide))
  · rw [iteratedDeriv_scomp_two (hlog 2) (hg.contDiffAt.of_le (by simp)), hg0,
      ← iteratedDeriv_one, hd 1 (by decide) (by decide), hd 2 (by decide) (by decide),
      Real.deriv_log, log_derivative_one 2 (by decide)]
    norm_num [cumulantWeight, moment]
    ring

/-- The first cumulant is the mean. -/
theorem realCumulant_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    realCumulant P X 1 = ∫ x, X x ∂P := by
  simpa using cumulant_one_two P X 1 (Or.inl rfl)

/-- The second cumulant is the variance on a probability space. -/
theorem realCumulant_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : MemLp X 2 P) :
    realCumulant P X 2 = Var[X; P] := by
  rw [cumulant_one_two P X 2 (Or.inr rfl), variance_eq_sub hX]
  rfl

/-- Scalar cumulant convergence gives convergence of each moment to its Gaussian value. -/
theorem tendsto_moments_gaussian_of_cumulants
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (X : ∀ n, Ω n → ℝ)
    {a : ℝ} {V : ℝ≥0} (hLp₂ : ∀ n, MemLp (X n) 2 (P n))
    (hmean : Tendsto (fun n => ∫ x, X n x ∂P n) atTop (𝓝 a))
    (hvar : Tendsto (fun n => Var[X n; P n]) atTop (𝓝 (V : ℝ)))
    (hc : ∀ k ≥ 3, Tendsto (fun n => realCumulant (P n) (X n) k) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto (fun n => ∫ x, X n x ^ k ∂P n) atTop
      (𝓝 (∫ x, x ^ k ∂gaussianReal a V)) := by
  have hκ (j : ℕ) (hj : 0 < j) :
      Tendsto (fun n => realCumulant (P n) (X n) j) atTop
        (𝓝 (realCumulant (gaussianReal a V) id j)) := by
    rw [gaussian_cumulant hj]
    by_cases h1 : j = 1
    · subst j
      simpa [realCumulant_one] using hmean
    · by_cases h2 : j = 2
      · subst j
        simpa only [realCumulant_two _ _ (hLp₂ _), ite_eq_right h1, ite_true] using hvar
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact hc _ (by omega)
  have h (n : ℕ) : (∫ x, X n x ^ k ∂P n) =
      ∑ c : OrderedFinpartition k, ∏ j, realCumulant (P n) (X n) (c.partSize j) :=
    moment_eq_sum_cumulantPolynomial (fun j => ∫ x, X n x ^ j ∂P n) (by simp) k
  have hG : (∫ x, x ^ k ∂gaussianReal a V) =
      ∑ c : OrderedFinpartition k, ∏ j, realCumulant (gaussianReal a V) id (c.partSize j) :=
    moment_eq_sum_cumulantPolynomial (fun j => ∫ x, x ^ j ∂gaussianReal a V) (by simp) k
  simp_rw [h, hG]
  exact tendsto_finsetSum _ fun c _ =>
    tendsto_finsetProd _ fun j _ => hκ _ (c.partSize_pos j)

end TiltedIsing.Impl.Probability
