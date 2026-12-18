-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.V2.HsLocInterfaces
import all TiltedIsing.Impl.V2.LocalFieldFourier

/-!
# Fourier reconstruction on a local Sobolev window
-/

open MeasureTheory Set Function
open scoped ComplexConjugate FourierTransform ENNReal RealInnerProductSpace

namespace TiltedIsing.V2

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def windowFrequency (L : ℝ) (m : ℤ × ℤ) : Plane :=
  (-L⁻¹) • WithLp.toLp 2 ![(m.1 : ℝ), (m.2 : ℝ)]

private def synthesisPhase (ξ x : Plane) : ℂ :=
  Complex.exp (Complex.ofReal (-2 * Real.pi * inner ℝ x ξ) * Complex.I)

private theorem synthesisPhase_sub (ξ p x : Plane) :
    synthesisPhase (ξ - p) x = synthesisPhase ξ x * conj (synthesisPhase p x) := by
  unfold synthesisPhase
  rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_right]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private theorem mFourier_windowFrequency {L : ℝ} (hL : 0 < L) (m : ℤ × ℤ) (t : Torus) :
    UnitAddTorus.mFourier (frequencyEquiv m) t =
      synthesisPhase (windowFrequency L m) (torusPoint L t) := by
  rw [frequencyEquiv_apply, mFourier_torusPoint hL]
  unfold synthesisPhase windowFrequency angle
  rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
    conj_trivial]
  congr 1
  push_cast
  ring

private theorem integral_torusPoint_of_support {L : ℝ} (hL : 0 < L) {f : Plane → ℂ}
    (hf : support f ⊆ periodBox L) :
    (∫ t, f (torusPoint L t)) = (L ^ 2)⁻¹ • ∫ x, f x := by
  rw [integral_torusPoint hL, setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun x hx ↦ notMem_support.mp fun h ↦ hx (hf h)

private theorem mFourierCoeff_windowFrequency {L : ℝ} (hL : 0 < L) {f : Plane → ℂ}
    (hf : support f ⊆ periodBox L) (m : ℤ × ℤ) :
    UnitAddTorus.mFourierCoeff (fun t ↦ f (torusPoint L t)) (-frequencyEquiv m) =
      (L ^ 2)⁻¹ • 𝓕 f (windowFrequency L m) := by
  rw [UnitAddTorus.mFourierCoeff, neg_neg, Real.fourier_eq']
  simp_rw [smul_eq_mul, mFourier_windowFrequency hL m]
  refine integral_torusPoint_of_support hL (f := fun x ↦
    synthesisPhase (windowFrequency L m) x * f x) ?_
  intro x hx
  exact hf (fun hz ↦ hx (by simp [hz]))

private theorem mFourierCoeff_memLp {f : Torus → ℂ} (hf : MemLp f 2 volume) (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (hf.toLp f) n = UnitAddTorus.mFourierCoeff f n :=
  integral_congr_ae (Filter.EventuallyEq.rfl.smul hf.coeFn_toLp)

private theorem memLp_torusPoint {L : ℝ} (hL : 0 < L) {f : Plane → ℂ} (hf : Continuous f) :
    MemLp (fun t ↦ f (torusPoint L t)) 2 volume := by
  obtain ⟨C, hC⟩ := (isCompact_halfPeriodBox L).bddAbove_image hf.norm.continuousOn
  refine MemLp.of_bound (hf.measurable.comp (measurable_torusPoint L)).aestronglyMeasurable C
    (.of_forall fun t ↦ ?_)
  exact hC ⟨_, periodBox_subset_halfPeriodBox L (torusPoint_mem L hL t), rfl⟩

/-- Parseval on the period box, indexed by the signed frequencies of the real window array. -/
private theorem hasSum_windowFourier {L : ℝ} (hL : 0 < L) {f b : Plane → ℂ}
    (hf : Continuous f) (hb : Continuous b) (hfs : support f ⊆ periodBox L)
    (hbs : support b ⊆ periodBox L) (ξ : Plane) :
    HasSum (fun m : ℤ × ℤ ↦ (L ^ 2)⁻¹ •
      (𝓕 f (ξ - windowFrequency L m) * 𝓕 b (windowFrequency L m)))
      (𝓕 (fun x ↦ f x * b x) ξ) := by
  let F : Plane → ℂ := fun x ↦ conj (synthesisPhase ξ x * f x)
  have hF : Continuous F := by
    unfold F synthesisPhase
    fun_prop
  let fLp := memLp_torusPoint hL hF
  let bLp := memLp_torusPoint hL hb
  let e := frequencyEquiv.trans (Equiv.neg (Fin 2 → ℤ))
  have h := e.hasSum_iff.mpr (UnitAddTorus.hasSum_prod_mFourierCoeff
    (fLp.toLp _) (bLp.toLp _))
  have hcoeff (m : ℤ × ℤ) :
      conj (UnitAddTorus.mFourierCoeff (fLp.toLp _) (e m)) =
        (L ^ 2)⁻¹ • 𝓕 f (ξ - windowFrequency L m) := by
    rw [mFourierCoeff_memLp fLp]
    change conj (UnitAddTorus.mFourierCoeff _ (-frequencyEquiv m)) = _
    rw [UnitAddTorus.mFourierCoeff, neg_neg, ← integral_conj, Real.fourier_eq']
    have heq (t : Torus) :
        conj (UnitAddTorus.mFourier (frequencyEquiv m) t • F (torusPoint L t)) =
          synthesisPhase (ξ - windowFrequency L m) (torusPoint L t) * f (torusPoint L t) := by
      dsimp only [F]
      rw [smul_eq_mul, map_mul, Complex.conj_conj, mFourier_windowFrequency hL,
        synthesisPhase_sub]
      ring
    simp_rw [heq]
    change (∫ t, synthesisPhase (ξ - windowFrequency L m) (torusPoint L t) * f (torusPoint L t)) =
      (L ^ 2)⁻¹ • ∫ x, synthesisPhase (ξ - windowFrequency L m) x * f x
    refine integral_torusPoint_of_support hL (f := fun x ↦
      synthesisPhase (ξ - windowFrequency L m) x * f x) ?_
    intro x hx
    exact hfs (fun hz ↦ hx (by simp [hz]))
  have hval :
      (∫ t, conj (fLp.toLp _ t) * bLp.toLp _ t) =
        (L ^ 2)⁻¹ • 𝓕 (fun x ↦ f x * b x) ξ := by
    rw [Real.fourier_eq']
    calc
      _ = ∫ t, synthesisPhase ξ (torusPoint L t) *
          (f (torusPoint L t) * b (torusPoint L t)) := by
        apply integral_congr_ae
        filter_upwards [fLp.coeFn_toLp, bLp.coeFn_toLp] with t ht hs
        rw [ht, hs]
        dsimp only [F]
        rw [Complex.conj_conj, mul_assoc]
      _ = _ := by
        refine integral_torusPoint_of_support hL (f := fun x ↦ synthesisPhase ξ x * (f x * b x)) ?_
        intro x hx
        exact hfs (fun hz ↦ hx (by simp [hz]))
  rw [hval] at h
  have hscaled := h.const_smul (L ^ 2)
  rw [smul_inv_smul₀ (pow_ne_zero _ hL.ne')] at hscaled
  refine hscaled.congr_fun fun m ↦ ?_
  symm
  change (L ^ 2) • (conj (UnitAddTorus.mFourierCoeff (fLp.toLp _) (e m)) *
    UnitAddTorus.mFourierCoeff (bLp.toLp _) (-frequencyEquiv m)) = _
  rw [hcoeff, mFourierCoeff_memLp bLp, mFourierCoeff_windowFrequency hL hbs]
  simp only [Complex.real_smul]
  push_cast
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp

/-- The two real coordinates at a signed frequency give the squared complex modulus. -/
private theorem windowArray_norm_sq_eq_fourier {s : ℝ} (hs : 0 ≤ s) {χ : ℕ → Plane → ℝ}
    (hχ : IsWindowCutoff χ) (j : ℕ) {f : Plane → ℝ}
    (hf : MemLp (torusWindow χ j f) 2 volume) :
    HasSum (fun m : ℤ × ℤ ↦ (modeWeight s m *
      ‖𝓕 (fun x ↦ ((χ j x * f x : ℝ) : ℂ)) (windowFrequency (period j) m)‖) ^ 2)
      (‖windowArray hs χ j hf‖ ^ 2) := by
  let a := windowArray hs χ j hf
  have hsum : Summable (fun i : Mode ↦ ‖a i‖ ^ 2) := by
    simpa using (lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have hrows := (summable_prod_of_nonneg (fun i : Mode ↦ sq_nonneg ‖a i‖)).mp hsum |>.2
  rw [show ‖windowArray hs χ j hf‖ ^ 2 = ‖a‖ ^ 2 from rfl, hnorm, hsum.tsum_prod]
  refine hrows.hasSum.congr_fun fun m ↦ ?_
  symm
  let z := 𝓕 (fun x ↦ ((χ j x * f x : ℝ) : ℂ)) (windowFrequency (period j) m)
  have hparts (b : Bool) : a (m, b) = modeWeight s m * complexPart b z := by
    have hbs : support (fun x ↦ ((χ j x * f x : ℝ) : ℂ)) ⊆ periodBox (period j) := by
      intro x hx
      apply tsupport_cutoff_subset_periodBox hχ j
      exact subset_tsupport _ (fun hz ↦ hx (by simp [hz]))
    have hc : UnitAddTorus.mFourierCoeff (torusWindow χ j f) (-frequencyEquiv m) =
        (period j ^ 2)⁻¹ • z := mFourierCoeff_windowFrequency (period_pos j) hbs m
    change (period j ^ 2) * (modeWeight s m * complexPart b
      (UnitAddTorus.mFourierBasis.repr (hf.toLp _) (-frequencyEquiv m))) = _
    rw [UnitAddTorus.mFourierBasis_repr, mFourierCoeff_memLp hf]
    rw [hc]
    have hL : period j ≠ 0 := (period_pos j).ne'
    have hpart : complexPart b ((period j ^ 2)⁻¹ • z) =
        (period j ^ 2)⁻¹ * complexPart b z := by
      rw [Complex.real_smul]
      cases b <;> simp only [complexPart, Bool.false_eq_true, ite_false, ite_true,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero]
    rw [hpart]
    field_simp
  rw [tsum_fintype, Fintype.sum_bool, hparts, hparts]
  simp only [complexPart, Bool.false_eq_true, ite_false, ite_true, Real.norm_eq_abs, sq_abs]
  change (modeWeight s m * z.im) ^ 2 + (modeWeight s m * z.re) ^ 2 =
    (modeWeight s m * ‖z‖) ^ 2
  simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]
  ring

end

end TiltedIsing.V2
