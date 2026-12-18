-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSampledTaylorDifference
import Mathlib.Tactic

/-!
# Taylor averages of translated sampling rows

The two Taylor coefficient rows are interval averages of the translated
rows. Their unweighted mass is bounded by the same scale-uniform constant.
The bound concerns the coefficient mass, leaving the directional derivatives
as explicit factors on the field probes.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG
open MeasureTheory

variable (c0 : ℝ)

private theorem signedProbePhase_add_smul (plus : Bool) (q x d : ℝ × ℝ) (t : ℝ) :
    signedProbePhase plus q (x + t • d) =
      signedProbePhase plus q x * Complex.exp (directionalProbe plus d q * (t : ℂ)) := by
  cases plus <;> simp only [signedProbePhase, directionalProbe, Bool.false_eq_true,
    ite_false, ite_true, ← Complex.exp_add]
  all_goals
    congr 1
    simp only [momentumPairing, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg]
    ring

private theorem continuous_signedProbePhase_line (plus : Bool) (q x d : ℝ × ℝ) :
    Continuous (fun t : ℝ => signedProbePhase plus q (x + t • d)) := by
  cases plus <;> simp only [signedProbePhase, Bool.false_eq_true, ite_false, ite_true,
    momentumPairing] <;> fun_prop

/-- Taking a parameter average of a translated multiplier commutes with
the finite Fourier sampling row. -/
theorem fourierProbeRow_average_eq_integral (L : ℝ) (N : ℕ) (plus : Bool)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) (a : ℝ → ℂ) (ha : Continuous a)
    (j : Fin N × Fin N) :
    fourierProbeRow c0 L N plus (fun n =>
      let q := adaptedMode L n
      m q * signedProbePhase plus q x *
        (∫ t : ℝ in 0..1, a t * Complex.exp (directionalProbe plus d q * (t : ℂ)))) j =
      ∫ t : ℝ in 0..1, a t * fourierProbeRow c0 L N plus
        (fun n => m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) (x + t • d)) j := by
  let A (n : ℤ × ℤ) (t : ℝ) :=
    a t * (m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) (x + t • d)) *
      (signedSamplePhase N plus n j)⁻¹
  have hA (n : ℤ × ℤ) : Continuous (A n) :=
    (ha.mul (continuous_const.mul (continuous_signedProbePhase_line plus _ _ _))).mul continuous_const
  have hprod (t : ℝ) :
      a t * fourierProbeRow c0 L N plus
        (fun n => m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) (x + t • d)) j =
      ((N : ℂ) ^ 2)⁻¹ * ∑ n ∈ irModes c0 L, A n t := by
    rw [fourierProbeRow, ← mul_assoc, mul_comm (a t), mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    dsimp [A]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun n _ => (hA n).intervalIntegrable _ _)]
  unfold fourierProbeRow
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  apply congrArg (fun f : ℝ → ℂ => ∫ t in 0..1, f t)
  funext t
  simp only [A, signedProbePhase_add_smul]
  ring

private theorem sum_norm_integral_le {ι : Type*} [Fintype ι]
    (r : ι → ℝ → ℂ) (hr : ∀ j, Continuous (r j)) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ j, ‖r j t‖ ≤ C) :
    ∑ j, ‖∫ t in (0 : ℝ)..1, r j t‖ ≤ C := by
  calc
    _ ≤ ∑ j, ∫ t in (0 : ℝ)..1, ‖r j t‖ :=
      Finset.sum_le_sum fun j _ => intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ t in (0 : ℝ)..1, ∑ j, ‖r j t‖ :=
      (intervalIntegral.integral_finsetSum
        (fun j _ => (hr j).norm.intervalIntegrable 0 1)).symm
    _ ≤ ∫ _ : ℝ in 0..1, C :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_finsetSum _ fun j _ => (hr j).norm).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hC
    _ = C := by simp

/-- A Taylor average with a continuous weight of modulus at most one has
scale-uniform sampling mass. The constant is common to weights `1`
and `1-t`, both field colors and arbitrary displacements. -/
theorem fourierProbeRow_average_mass_le (hc : 0 < c0) (m : ℝ × ℝ → ℂ)
    (hsmooth : ContDiff ℝ ∞ m) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ (plus : Bool) (x d : ℝ × ℝ)
      (a : ℝ → ℂ), Continuous a → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a t‖ ≤ 1) →
      ∑ j : Fin N × Fin N, ‖fourierProbeRow c0 L N plus (fun n =>
        let q := adaptedMode L n
        m ((2 : ℝ) ^ k • q) * signedProbePhase plus q x *
          (∫ t : ℝ in 0..1, a t * Complex.exp (directionalProbe plus d q * (t : ℂ)))) j‖ ≤ C := by
  obtain ⟨C, hC, hrow⟩ := fourierProbeRow_translated_bound c0 hc m hsmooth hm 0
  refine ⟨C, hC, fun k L hL N hN hmesh plus x d a ha ha1 => ?_⟩
  simp_rw [fourierProbeRow_average_eq_integral c0 L N plus (fun q => m ((2 : ℝ) ^ k • q))
    x d a ha]
  apply sum_norm_integral_le
  · intro j
    apply ha.mul
    unfold fourierProbeRow
    apply continuous_const.mul
    apply continuous_finsetSum
    intro n _
    exact (continuous_const.mul (continuous_signedProbePhase_line plus _ _ _)).mul continuous_const
  · intro t ht
    let F (n : ℤ × ℤ) := m ((2 : ℝ) ^ k • adaptedMode L n) *
      signedProbePhase plus (adaptedMode L n) (x + t • d)
    calc
      _ ≤ ∑ j : Fin N × Fin N, ‖fourierProbeRow c0 L N plus F j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (ha1 t ht)
      _ ≤ C := by
        simpa only [F, scalePositionMoment, pow_zero, one_mul, mul_one] using
          hrow k hL hN hmesh (x + t • d) plus

end TiltedIsing.Impl.Reference.GMT20Parameters
