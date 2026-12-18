-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
public import TiltedIsing.Impl.RG.DefsAnalytic
import TiltedIsing.Impl.Reference.GMT17PureLocalGevreyComposition
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import TiltedIsing.Impl.RG.InfraredShellInstanceComposition
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Radial Gevrey bounds for the prescribed profile

The scalar profile is flat near the origin. On its transition
annulus the square root has factorial derivative bounds, so the radial
extension retains the Gevrey-2 regularity used for spatial decay.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem iteratedDeriv_sqrt_formula (n : ℕ) :
    ∃ a : ℝ, |a| ≤ (n.factorial : ℝ) ∧
      ∀ t : ℝ, 0 < t → iteratedDeriv n Real.sqrt t = a * t ^ ((1 / 2 : ℝ) - n) := by
  induction n with
  | zero =>
    exact ⟨1, by norm_num, fun t _ => by simp [Real.sqrt_eq_rpow]⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨a * (1 / 2 - (n : ℝ)), ?_, ?_⟩
    · rw [abs_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]
      gcongr
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    · intro t ht
      have heq : iteratedDeriv n Real.sqrt =ᶠ[𝓝 t]
          (fun y => a * y ^ ((1 / 2 : ℝ) - n)) := by
        filter_upwards [Ioi_mem_nhds ht] with y hy
        exact h y hy
      rw [iteratedDeriv_succ, heq.deriv_eq, Nat.cast_succ]
      have hd := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ) - n)
        (Or.inl ht.ne')).const_mul a
      rw [hd.deriv]
      rw [show (1 / 2 : ℝ) - n - 1 = 1 / 2 - ((n : ℝ) + 1) by ring]
      ring

private theorem sqrt_analytic_jet_bound {t : ℝ} (ht : 1 ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n Real.sqrt t‖ ≤ (n.factorial : ℝ) := by
  obtain ⟨a, ha, h⟩ := iteratedDeriv_sqrt_formula n
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h t (zero_lt_one.trans_le ht),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : t ^ ((1 / 2 : ℝ) - n) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  simpa using mul_le_mul ha hp (Real.rpow_nonneg (by positivity) _) (by positivity)

private noncomputable def radiusSquared (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 2

private noncomputable def radiusHessian : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
  (2 : ℝ) •
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem contDiff_radiusSquared : ContDiff ℝ ∞ radiusSquared := by
  unfold radiusSquared
  fun_prop

private theorem fderiv_radiusSquared : fderiv ℝ radiusSquared = radiusHessian := by
  funext q
  unfold radiusSquared
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).pow 2).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).pow 2)
  change fderiv ℝ ((fun x : ℝ × ℝ => x.1 ^ 2) + fun x => x.2 ^ 2) q = _
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [radiusHessian]
  ring

private theorem radiusSquared_analytic_jet_bound {q : ℝ × ℝ} (hq : ‖q‖ ≤ 2) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖iteratedFDeriv ℝ n radiusSquared q‖ ≤
      (n.factorial : ℝ) * (2 * ‖radiusHessian‖ + 1)^n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, ← norm_iteratedFDeriv_fderiv, fderiv_radiusSquared]
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one,
      one_mul, pow_one]
    exact (radiusHessian.le_opNorm q).trans (by nlinarith [norm_nonneg radiusHessian])
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_one, radiusHessian.fderiv]
    norm_num
    nlinarith [norm_nonneg radiusHessian, sq_nonneg ‖radiusHessian‖]
  · rw [shellGlue_linear_high_derivative radiusHessian q (n + 2) (by omega)]
    positivity

private theorem radialProfile_annular_bound (P : GMT20Parameters) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q, 1 ≤ planeNorm q → planeNorm q ≤ 2 →
      ∀ n : ℕ, ‖iteratedFDeriv ℝ n (fun y => P.chi (planeNorm y)) q‖ ≤
        A * B^n * (n.factorial : ℝ)^2 := by
  obtain ⟨C, hC, hχ⟩ := P.chi.gevrey
  let B := max 1 C
  let D := 2 * ‖radiusHessian‖ + 1
  let U : Set (ℝ × ℝ) := {q | 0 < radiusSquared q}
  let V : Set ℝ := Ioi 0
  have hU : IsOpen U := isOpen_lt continuous_const contDiff_radiusSquared.continuous
  have hV : IsOpen V := isOpen_Ioi
  have hmap : MapsTo radiusSquared U V := fun _ h => h
  have hroot : ContDiffOn ℝ ∞ Real.sqrt V :=
    contDiffOn_id.sqrt (fun t ht => (show 0 < t from ht).ne')
  have hχroot : ContDiffOn ℝ ∞ (P.chi.toFun ∘ Real.sqrt) V :=
    P.chi.smooth.comp_contDiffOn hroot
  have hB : 1 ≤ B := le_max_left _ _
  have h8B : 1 ≤ 4 * B := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C, 4 * (4 * B) * D, hC, by positivity, ?_⟩
  intro q hq₁ hq₂ n
  have hsq : planeNorm q ^ 2 = radiusSquared q := Real.sq_sqrt (by positivity)
  have hqn : ‖q‖ ≤ 2 := (norm_le_planeNorm q).trans hq₂
  have hqU : q ∈ U := by change 0 < radiusSquared q; nlinarith
  have ht : 1 ≤ radiusSquared q := by nlinarith
  have hχjet (j : ℕ) :
      ‖iteratedFDerivWithin ℝ j (P.chi.toFun ∘ Real.sqrt) V (radiusSquared q)‖ ≤
        C * (4 * B)^j * (j.factorial : ℝ)^2 := by
    have h := norm_iteratedFDerivWithin_comp_gevreyTwo_le hV isOpen_univ (hmap hqU)
      (mapsTo_univ _ _) P.chi.smooth.contDiffOn hroot
      (A := C) (B := B) (D := 1) hC.le hB zero_lt_one j 0
      (fun i _ => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          Real.norm_eq_abs, Nat.add_zero]
        apply (hχ i _).trans
        rw [pow_succ, mul_comm (C^i)]
        gcongr
        exact le_max_right _ _)
      (fun i hi _ => by
        rw [iteratedFDerivWithin_of_isOpen i hV (hmap hqU), one_pow, mul_one]
        exact sqrt_analytic_jet_bound ht i hi)
    simpa using h
  have h := norm_iteratedFDerivWithin_comp_gevreyTwo_le hU hV hqU hmap hχroot
    contDiff_radiusSquared.contDiffOn hC.le h8B hD n 0
    (fun j _ => by simpa using hχjet j)
    (fun j hj _ => by
      rw [iteratedFDerivWithin_of_isOpen j hU hqU]
      exact radiusSquared_analytic_jet_bound hqn j hj)
  rw [iteratedFDerivWithin_of_isOpen n hU hqU] at h
  simpa [Function.comp_def, planeNorm, radiusSquared] using h

/-- The radial extension of any admissible scalar cutoff is Gevrey-2. -/
theorem radialProfile_gevrey (P : GMT20Parameters) :
    IsGevreyTwo (fun q => P.chi (planeNorm q)) := by
  obtain ⟨A, B, hA, hB, hbound⟩ := radialProfile_annular_bound P
  have he : (fun q => P.chi (planeNorm q)) = P.irCutoff 2 0 := by
    funext q
    simp [irCutoff, irProfile]
  refine ⟨he ▸ P.contDiff_irCutoff 2 (by norm_num) 0, max 1 A, B, by positivity, hB, ?_⟩
  intro n q
  by_cases h₁ : planeNorm q < 1
  · have hz : (fun y => P.chi (planeNorm y)) =ᶠ[𝓝 q] (fun _ => (1 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_planeNorm continuous_const).mem_nhds h₁] with y hy
      exact P.chi.eq_one _ hy.le
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    cases n with
    | zero => simp
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
  by_cases h₂ : 2 < planeNorm q
  · have hz : (fun y => P.chi (planeNorm y)) =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_planeNorm).mem_nhds h₂] with y hy
      exact P.chi.eq_zero _ hy.le
    rw [(hz.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
  exact (hbound q (le_of_not_gt h₁) (le_of_not_gt h₂) n).trans (by gcongr; exact le_max_right _ _)

/-- The actual cutoff at a fixed scale inherits the supplied scalar Gevrey
bound, with its argument rescaled by the dyadic scale. -/
theorem irCutoff_gevrey (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) (k : ℕ) :
    IsGevreyTwo (P.irCutoff c0 k) := by
  let a : ℝ := 2 * 2^k / c0
  have ha : 0 < a := by dsimp [a]; positivity
  convert isGevreyTwo_translate_scale _ P.radialProfile_gevrey (0 : ℝ × ℝ) a ha using 1
  funext q
  simp only [zero_add, irCutoff, irProfile, planeNorm_smul, abs_of_pos ha, a]
  congr 1
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
