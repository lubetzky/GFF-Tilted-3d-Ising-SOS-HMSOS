-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardSymmetry
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardEvaluation
public import TiltedIsing.Impl.RG.SharpTwoEdgeLocalizedTrees
import Mathlib.Tactic

/-! # The mixed-density cutoff transfer in Fourier variables

§5.7.2 [`sec:height-covariance`] with GMT20 (4.7), (4.15). The position integral of
`referenceMixedDensityCutoffTransfer` against `e^{-i p·x}` is evaluated with torus
orthogonality, `∫_{[0,L]²} e^{-i(2π/L)(k+q)·x} dx = L² [k + q = 0]`, and the second
density `ρ_ω(0) = Σ_{q'} ρ̂_ω(q')` is expanded. Momentum conservation
(`gmt20WardConnected_densityFourier_eq_zero`) removes every `q' ≠ k`, so

  `transfer = L² · κ_g(ρ̂_{!ω}(-k), ρ̂_ω(k))`

exactly, at every `L, N` and every `k` (`referenceMixedDensityCutoffTransfer_eq_fourier`).
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.RG

/-- One-dimensional torus orthogonality. -/
theorem torusPhase_integral (L : ℝ) (hL : 0 < L) (m : ℤ) :
    ∫ t in Set.Icc 0 L, Complex.exp (-Complex.I * ((2 * Real.pi / L * m * t : ℝ) : ℂ)) =
      if m = 0 then (L : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le]
  split_ifs with hm
  · subst hm
    simp
  · set c : ℂ := -Complex.I * ((2 * Real.pi / L * m : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      have : (2 * Real.pi / L * m : ℝ) ≠ 0 := by
        have := Real.pi_pos
        have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
        positivity
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr this)
    have hf : (fun t : ℝ => Complex.exp (-Complex.I * ((2 * Real.pi / L * m * t : ℝ) : ℂ))) =
        fun t : ℝ => Complex.exp (c * t) := by
      funext t
      congr 1
      simp only [c]
      push_cast
      ring
    rw [hf, integral_exp_mul_complex hc]
    have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hL' : c * (L : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [c]
      push_cast
      field_simp
    rw [hL', Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Two-dimensional torus orthogonality for the transfer integral. -/
theorem torusCharacter_integral (L : ℝ) (hL : 0 < L) (k p : ℤ × ℤ) :
    ∫ x : ℝ × ℝ in (Set.Icc 0 L) ×ˢ (Set.Icc 0 L),
      Complex.exp (-Complex.I *
        (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ)) *
        referenceDensityTorusDifferencePhase L x p =
      if k + p = 0 then (L : ℂ) ^ 2 else 0 := by
  have hf : (fun x : ℝ × ℝ => Complex.exp (-Complex.I *
        (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ)) *
        referenceDensityTorusDifferencePhase L x p) =
      fun x => Complex.exp (-Complex.I * ((2 * Real.pi / L * ((k.1 + p.1 : ℤ) : ℝ) * x.1 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi / L * ((k.2 + p.2 : ℤ) : ℝ) * x.2 : ℝ) : ℂ)) := by
    funext x
    simp only [referenceDensityTorusDifferencePhase, momentumPairing, ← Complex.exp_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 1
    push_cast
    ring
  rw [hf, Measure.volume_eq_prod, setIntegral_prod_mul (fun t : ℝ =>
      Complex.exp (-Complex.I * ((2 * Real.pi / L * ((k.1 + p.1 : ℤ) : ℝ) * t : ℝ) : ℂ)))
    (fun t : ℝ => Complex.exp (-Complex.I * ((2 * Real.pi / L * ((k.2 + p.2 : ℤ) : ℝ) * t : ℝ) : ℂ))),
    torusPhase_integral L hL, torusPhase_integral L hL]
  by_cases h : k + p = 0
  · have h1 : k.1 + p.1 = 0 := congrArg Prod.fst h
    have h2 : k.2 + p.2 = 0 := congrArg Prod.snd h
    simp [h, h1, h2, pow_two]
  · have h' : ¬ (k.1 + p.1 = 0 ∧ k.2 + p.2 = 0) := fun hh => h (Prod.ext hh.1 hh.2)
    rw [if_neg h]
    by_cases h1 : k.1 + p.1 = 0
    · rw [if_pos h1, if_neg fun h2 => h' ⟨h1, h2⟩, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The connected Ward pairing of two Grassmann insertions. -/
noncomputable def gmt20WardKappa (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (A B : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) : ℂ :=
  gmt20WardInsertion P L hL N (A * B) / gmt20WardInsertion P L hL N 1 -
    gmt20WardInsertion P L hL N A * gmt20WardInsertion P L hL N B /
      (gmt20WardInsertion P L hL N 1) ^ 2

/-- The Ward insertion as a linear functional. -/
noncomputable def gmt20WardInsertionLinear (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ :=
  (gaussianExpectationLinearMap (gmt20WardGaussianKernel P L hL N)
      (gmt20WardGaussianKernel_det_ne_zero P L hL N)).comp
    (LinearMap.mulLeft ℂ (grassmannExp (gmt20WardInteraction P L hL N)
      (gmt20WardInteraction_even_zeroScalar P L hL N).1
      (gmt20WardInteraction_even_zeroScalar P L hL N).2))

theorem gmt20WardInsertionLinear_apply (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (Y : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gmt20WardInsertionLinear P L hL N Y = gmt20WardInsertion P L hL N Y := by
  simp [gmt20WardInsertionLinear, gmt20WardInsertion, gaussianExpectationLinearMap_apply]

@[simp] theorem gmt20WardInsertion_zero (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) : gmt20WardInsertion P L hL N 0 = 0 := by
  rw [← gmt20WardInsertionLinear_apply, map_zero]

theorem gmt20WardKappa_sum_left (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (B : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gmt20WardKappa P L hL N (∑ i ∈ s, c i • A i) B =
      ∑ i ∈ s, c i * gmt20WardKappa P L hL N (A i) B := by
  simp only [gmt20WardKappa, ← gmt20WardInsertionLinear_apply, Finset.sum_mul, smul_mul_assoc,
    map_sum, map_smul, smul_eq_mul]
  simp only [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem gmt20WardKappa_sum_right (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ)
    {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)))
    (B : ι → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
    gmt20WardKappa P L hL N A (∑ i ∈ s, c i • B i) =
      ∑ i ∈ s, c i * gmt20WardKappa P L hL N A (B i) := by
  simp only [gmt20WardKappa, ← gmt20WardInsertionLinear_apply, Finset.mul_sum, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Position to Fourier.** The mixed-density cutoff transfer is `L²` times the
connected Ward pairing of the two opposite density modes. -/
theorem referenceMixedDensityCutoffTransfer_eq_fourier (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool) :
    referenceMixedDensityCutoffTransfer P L hL N k ω = (L : ℂ) ^ 2 *
      gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) (-k))
        (referenceDensityTorusDensityFourier L hL N ω k) := by
  set D := referenceDensityTorusDifferenceSet L hL N
  set B := referenceDensityTorusDensity L hL N ω 0
  have hB : gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) (-k)) B =
      gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) (-k))
        (referenceDensityTorusDensityFourier L hL N ω k) := by
    have hB' : B = ∑ q ∈ D, (1 : ℂ) • referenceDensityTorusDensityFourier L hL N ω q := by
      simp only [B, referenceDensityTorusDensity, referenceDensityTorusDifferencePhase]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp
    rw [hB', gmt20WardKappa_sum_right]
    simp only [one_mul]
    rw [Finset.sum_eq_single k]
    · intro q _ hq
      have h := gmt20WardConnected_densityFourier_eq_zero P L hL N (!ω) ω (-k) q
        (fun h => hq (by rw [neg_add_eq_zero] at h; exact h.symm))
      exact h
    · intro hk
      rw [referenceDensityTorusDensityFourier_eq_zero_of_not_mem L hL N ω k hk]
      simp [gmt20WardKappa, gmt20WardInsertion_zero]
  rw [referenceMixedDensityCutoffTransfer_eq_adapted, ← hB]
  have hint (x : ℝ × ℝ) :
      (let p : ℝ × ℝ := (2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))
       let A := referenceDensityTorusDensity L hL N (!ω) x
       let B := referenceDensityTorusDensity L hL N ω 0
       let W := gmt20WardInsertion P L hL N
       Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) *
         (W (A * B) / W 1 - W A * W B / (W 1)^2)) =
      ∑ q ∈ D, (Complex.exp (-Complex.I *
          (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ)) *
        referenceDensityTorusDifferencePhase L x q) *
        gmt20WardKappa P L hL N (referenceDensityTorusDensityFourier L hL N (!ω) q) B := by
    change Complex.exp _ * gmt20WardKappa P L hL N (referenceDensityTorusDensity L hL N (!ω) x) B = _
    rw [referenceDensityTorusDensity, gmt20WardKappa_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp_rw [hint]
  rw [integral_finset_sum]
  · simp_rw [integral_mul_const, torusCharacter_integral L hL]
    rw [Finset.sum_eq_single (-k)]
    · rw [add_neg_cancel, if_pos rfl]
    · intro q _ hq
      rw [if_neg (fun h => hq (by rw [add_comm, add_eq_zero_iff_eq_neg] at h; exact h)),
        zero_mul]
    · intro hk
      rw [if_pos (add_neg_cancel k),
        referenceDensityTorusDensityFourier_eq_zero_of_not_mem L hL N (!ω) (-k) hk]
      simp [gmt20WardKappa, gmt20WardInsertion_zero]
  · intro q _
    apply Integrable.mul_const
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn
    unfold referenceDensityTorusDifferencePhase momentumPairing
    fun_prop

end TiltedIsing.Impl.RG
