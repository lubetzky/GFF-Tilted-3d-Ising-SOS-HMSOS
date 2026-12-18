-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
import Mathlib.Tactic

/-!
# Rooted weighted mass of Taylor interpolation rows

The translated sampler bound transfers to the segment average measured
from its root. The cost of moving the center is a single spatial weight
on the displacement. The dyadic gap in the work on pays this
cost and the first or second Taylor moment together.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory

variable (c0 : ℝ)

private theorem quotientRadius_add_le (L : ℝ) (u v : ℝ × ℝ) :
    quotientRadius L (u + v) ≤ quotientRadius L u + quotientRadius L v := by
  unfold quotientRadius
  apply max_le
  · exact (circDist_add_le L u.1 v.1).trans (add_le_add (le_max_left ..) (le_max_left ..))
  · exact (circDist_add_le L u.2 v.2).trans (add_le_add (le_max_right ..) (le_max_right ..))

private theorem quotientRadius_nonneg (L : ℝ) (u : ℝ × ℝ) : 0 ≤ quotientRadius L u :=
  (circDist_nonneg _ _).trans (le_max_left ..)

/-- Shifting the row center along its Taylor segment pays only the
stretched weight of the scaled displacement. -/
theorem taylorRowWeight_le_segment (L s b : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (p x d : ℝ × ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (b * Real.sqrt (quotientRadius L (s • (p - x)))) ≤
      Real.exp (b * Real.sqrt (s * ‖d‖)) *
        Real.exp (b * Real.sqrt (quotientRadius L (s • (p - (x + t • d))))) := by
  let u := s • (p - (x + t • d))
  let v := s • (t • d)
  have huv : s • (p - x) = u + v := by
    dsimp only [u, v]
    rw [← smul_add]
    congr 1
    abel
  have hv : quotientRadius L v ≤ s * ‖d‖ := by
    refine (quotientRadius_le_norm L v).trans ?_
    rw [show v = s • (t • d) from rfl, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hs
  have hR := (quotientRadius_add_le L u v).trans
    (add_le_add_right hv (quotientRadius L u))
  have hh := renormalizedStretchedWeight_add b 1 (quotientRadius L u) (s * ‖d‖)
    hb zero_le_one (quotientRadius_nonneg L u) (mul_nonneg hs (norm_nonneg _))
  simp only [renormalizedStretchedWeight, one_mul] at hh
  rw [huv]
  exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR) hb)).trans
    hh).trans_eq (mul_comm _ _)

private theorem sum_norm_integral_mul_le {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℂ) (hf : ∀ j, Continuous (f j))
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) {C : ℝ}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ j, ‖f j t‖ * w j ≤ C) :
    ∑ j, ‖∫ t in (0 : ℝ)..1, f j t‖ * w j ≤ C := by
  calc
    _ ≤ ∑ j, (∫ t in (0 : ℝ)..1, ‖f j t‖) * w j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (hw j)
    _ = ∫ t in (0 : ℝ)..1, ∑ j, ‖f j t‖ * w j := by
      simp_rw [← intervalIntegral.integral_mul_const]
      exact (intervalIntegral.integral_finsetSum
        (fun j _ => ((hf j).norm.mul continuous_const).intervalIntegrable 0 1)).symm
    _ ≤ ∫ _ : ℝ in 0..1, C :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_finsetSum _ fun j _ => (hf j).norm.mul continuous_const).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hC
    _ = C := by simp

/-- A translated row bound passes to a Taylor average at the root, with
the displacement weight factored out and a constant independent of scale. -/
theorem fourierProbeRow_average_weighted_mass_le_of_translated
    (L : ℝ) (N : ℕ) (m : ℝ × ℝ → ℂ) (plus : Bool) (b s : ℝ)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (ℓ : ℝ) {C : ℝ}
    (hrow : ∀ x : ℝ × ℝ, ∑ j : Fin N × Fin N,
      ‖fourierProbeRow c0 L N plus (fun n =>
        m (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x) j‖ *
        Real.exp (b * Real.sqrt (quotientRadius ℓ (s • (samplePoint L N j - x)))) ≤ C)
    (x d : ℝ × ℝ) (a : ℝ → ℂ) (ha : Continuous a)
    (ha1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a t‖ ≤ 1) :
    ∑ j : Fin N × Fin N, ‖fourierProbeRow c0 L N plus (fun n =>
      let q := adaptedMode L n
      m q * signedProbePhase plus q x *
        (∫ t : ℝ in 0..1, a t * Complex.exp (directionalProbe plus d q * (t : ℂ)))) j‖ *
      Real.exp (b * Real.sqrt (quotientRadius ℓ (s • (samplePoint L N j - x)))) ≤
        C * Real.exp (b * Real.sqrt (s * ‖d‖)) := by
  simp_rw [fourierProbeRow_average_eq_integral c0 L N plus m x d a ha]
  apply sum_norm_integral_mul_le
  · intro j
    apply ha.mul
    unfold fourierProbeRow
    apply continuous_const.mul
    apply continuous_finsetSum
    intro n _
    cases plus <;>
      simp only [signedProbePhase, Bool.false_eq_true, ite_false, ite_true, momentumPairing]
    all_goals fun_prop
  · intro j
    positivity
  · intro t ht
    let F (n : ℤ × ℤ) := m (adaptedMode L n) *
      signedProbePhase plus (adaptedMode L n) (x + t • d)
    let E := Real.exp (b * Real.sqrt (s * ‖d‖))
    let w (j : Fin N × Fin N) :=
      Real.exp (b * Real.sqrt (quotientRadius ℓ (s • (samplePoint L N j - (x + t • d)))))
    calc
      _ ≤ ∑ j : Fin N × Fin N, (‖fourierProbeRow c0 L N plus F j‖ * w j) * E := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        calc
          _ ≤ ‖fourierProbeRow c0 L N plus F j‖ * (E * w j) :=
            mul_le_mul
              (mul_le_of_le_one_left (norm_nonneg _) (ha1 t ht))
              (taylorRowWeight_le_segment ℓ s b hs hb (samplePoint L N j) x d ht)
              (by positivity) (norm_nonneg _)
          _ = _ := by ring
      _ ≤ C * E := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hrow (x + t • d)) (Real.exp_nonneg _)

/-- The first and second displacement moments of the sampled Taylor
rows are bounded with constants chosen before the scale, volume and
displacement. Taking the output scale to be half the input scale
supplies the factor `(1/2)^r` on the moment. -/
theorem fourierProbeRow_average_dyadic_moment_le_of_decay (hc : 0 < c0)
    (m : ℝ × ℝ → ℂ) (hsmooth : ContDiff ℝ ∞ m) (hm : ∀ q, c0 ≤ planeNorm q → m q = 0)
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 < b)
    (hdec : ∀ x : ℝ × ℝ, ‖shellInverseFourierInterpolation m x‖ ≤
      A * Real.exp (-b * Real.sqrt ‖x‖)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
      L ≤ N * (Real.pi / c0) → ∀ (plus : Bool) (x d : ℝ × ℝ)
      (a : ℝ → ℂ), Continuous a → (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖a t‖ ≤ 1) →
      ∀ (r : ℕ), r ≤ 2 →
      let s := ((2 : ℝ) ^ k)⁻¹
      (s * ‖d‖) ^ r * (∑ j : Fin N × Fin N, ‖fourierProbeRow c0 L N plus (fun n =>
        let q := adaptedMode L n
        m ((2 : ℝ) ^ k • q) * signedProbePhase plus q x *
          (∫ t : ℝ in 0..1, a t * Complex.exp (directionalProbe plus d q * (t : ℂ)))) j‖ *
        Real.exp (b / 2 * Real.sqrt (quotientRadius (L / 2 ^ k) (s • (samplePoint L N j - x))))) ≤
      K * (1 / 2 : ℝ) ^ r * Real.exp (b / 2 * Real.sqrt (2 * s * ‖d‖)) := by
  obtain ⟨C, hC, hrow⟩ := torusProbeKernel_sampleRow_sqrtWeight_le_of_decay c0 hc m hsmooth hm hA
    hb.le hdec
  obtain ⟨D, hD, hmoment⟩ := renormalizedStretchedWeight_scale_moment (b / 2) (by positivity)
  refine ⟨C * D, by positivity, fun k L hL N hN hmesh plus x d a ha ha1 r hr => ?_⟩
  let s := ((2 : ℝ) ^ k)⁻¹
  have hs : 0 < s := by dsimp [s]; positivity
  let m' (q : ℝ × ℝ) := m ((2 : ℝ) ^ k • q)
  have hrow' (x' : ℝ × ℝ) : ∑ j : Fin N × Fin N,
      ‖fourierProbeRow c0 L N plus
        (fun n => m' (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x') j‖ *
          Real.exp (b / 2 * Real.sqrt (quotientRadius (L / 2 ^ k)
            (s • (samplePoint L N j - x')))) ≤ C := by
    have h := hrow k hL hN hmesh x' plus
    rw [Finset.mul_sum] at h
    refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans h
    rw [fourierProbeRow_translated_eq_torusProbeKernel c0 hL.ne' hN plus m' x' j,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_assoc]
    simp only [neg_sub]
    rfl
  have havg := fourierProbeRow_average_weighted_mass_le_of_translated c0 L N m' plus
    (b / 2) s hs.le (by positivity) (L / 2 ^ k) hrow' x d a ha ha1
  have hmom := hmoment (2 * s) s ‖d‖ (by positivity) hs.le le_rfl (norm_nonneg _) r hr
  have hhalf : s / (2 * s) = (1 / 2 : ℝ) := by field_simp
  simp only [hhalf, renormalizedStretchedWeight] at hmom
  dsimp only
  change (s * ‖d‖) ^ r * _ ≤ _
  calc
    _ ≤ (s * ‖d‖) ^ r * (C * Real.exp (b / 2 * Real.sqrt (s * ‖d‖))) :=
      mul_le_mul_of_nonneg_left havg (by positivity)
    _ = C * ((s * ‖d‖) ^ r * Real.exp (b / 2 * Real.sqrt (s * ‖d‖))) := by ring
    _ ≤ C * (D * (1 / 2 : ℝ) ^ r * Real.exp (b / 2 * Real.sqrt (2 * s * ‖d‖))) :=
      mul_le_mul_of_nonneg_left hmom hC
    _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT20Parameters
