-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusGrid
public import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolJets
public import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Tactic

/-! # Squared Gram bounds on shifted reciprocal grids

See the proof of Corollary 5.35 [`cor:infrared-torus`]. Reciprocal counting and the actual source symbols imply
squared Gram bounds of order `s` for a shell and `s²` for its curvature
remainder, uniformly in the affine shift. The normalization `v*n²≤V`
expresses the lower covolume bound on the period basis.
-/

public section
open Classical MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The actual shell multiplier is uniformly bounded by `C/s_j`, on its
whole carrier, including outside the annulus. -/
theorem shellMultiplier_uniform_sup (D : InfraredShellData) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor q,
      ‖shellMultiplier D j flavor q‖ ≤ C / infraredScale D j := by
  obtain ⟨C, R, hC, hR, hj⟩ := rescaledShellMultiplier_uniform_coordinate_jets D
  refine ⟨C, hC, ?_⟩
  intro j flavor q
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hb := hj j flavor (s⁻¹ * q.1, s⁻¹ * q.2) 0 0
  simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
    Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at hb
  have he : rescaledShellMultiplier D j flavor (s⁻¹ * q.1, s⁻¹ * q.2) =
      (s : ℂ) * shellMultiplier D j flavor q := by
    unfold rescaledShellMultiplier
    change (s : ℂ) * shellMultiplier D j flavor (s * (s⁻¹ * q.1), s * (s⁻¹ * q.2)) = _
    simp only [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hb
  exact (le_div_iff₀ hs).mpr (by nlinarith)

/-- The normalized grid mass of a radius-`2s` ball is `O(s²)` whenever
`n*s≥cstar`. Counting is derived from the period basis, rather than assumed. -/
theorem infraredReciprocal_normalized_mass
    (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (B n s cstar v V : ℝ)
    (hB : 0 ≤ B) (hn : 0 < n) (hs : 0 < s) (hc : 0 < cstar)
    (hv : 0 ≤ v) (hV : v * n ^ 2 ≤ V) (hstop : cstar ≤ n * s)
    (hA : ∀ q, |(A.symm q).1| ≤ B * momentumNorm q ∧
      |(A.symm q).2| ≤ B * momentumNorm q)
    (shift : ℝ × ℝ) (S : Finset (ℤ × ℤ))
    (hS : ∀ z ∈ S, momentumNorm (infraredReciprocalPoint A n shift z) ≤ 2 * s) :
    v * S.card ≤ V * (4 * B + cstar⁻¹) ^ 2 * s ^ 2 := by
  have hb := infraredReciprocal_ball_card A B n (2 * s) hB hn (by positivity)
    hA shift 0 S (by simpa only [sub_zero] using hS)
  have hunit : 1 ≤ cstar⁻¹ * (n * s) := by
    exact (one_le_div hc).mpr hstop |>.trans_eq (by ring)
  have hbase : 2 * B * n * (2 * s) + 1 ≤ (4 * B + cstar⁻¹) * (n * s) := by
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * B * n * (2 * s) + 1) hbase 2
  calc
    _ ≤ v * ((4 * B + cstar⁻¹) * (n * s)) ^ 2 :=
      mul_le_mul_of_nonneg_left (hb.trans hsq) hv
    _ = (v * n ^ 2) * (4 * B + cstar⁻¹) ^ 2 * s ^ 2 := by ring
    _ ≤ _ := by gcongr

/-- Shell and remainder estimates for the actual discrete Fourier sums.
The Hilbert vectors come from their actual normalized counting measure.
These are the two squared Gram estimates at Corollary 5.35 [`cor:infrared-torus`].
-/
theorem infraredTorus_discrete_shell_gram (D : InfraredShellData) (B cstar V : ℝ)
    (hB : 0 ≤ B) (hc : 0 < cstar) (hV : 0 < V) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (n v : ℝ),
      0 < n → 0 ≤ v → v * n ^ 2 ≤ V →
      (∀ q, |(A.symm q).1| ≤ B * momentumNorm q ∧
        |(A.symm q).2| ≤ B * momentumNorm q) →
      ∀ j flavor, cstar ≤ n * infraredScale D j →
      ∀ (shift : ℝ × ℝ) (S : Finset (ℤ × ℤ)),
      (∀ z ∈ S, momentumNorm (infraredReciprocalPoint A n shift z) ≤ 2 * infraredScale D j) →
      ∀ rem : Bool,
      let m := if rem then fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q
        else shellMultiplier D j flavor
      let point := infraredReciprocalPoint A n shift
      ∃ U W : (ℝ × ℝ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure S point v),
        (∀ x y, (v : ℂ) * (∑ i ∈ S, m (point i) * Complex.exp
          (Complex.I * (momentumPairing (point i) (x - y) : ℂ))) = ⟪U x, W y⟫_ℂ) ∧
        (∀ x, ‖U x‖ ^ 2 ≤ C * infraredScale D j ^ (if rem then 2 else 1)) ∧
        (∀ y, ‖W y‖ ^ 2 ≤ C * infraredScale D j ^ (if rem then 2 else 1)) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := shellMultiplier_uniform_sup D
  obtain ⟨C₁, hC₁, hb₁⟩ := shellMultiplier_sub_linear_uniform_bound D
  let K := V * (4 * B + cstar⁻¹) ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K * (C₀ + C₁), by positivity, ?_⟩
  intro A n v hn hv hvn hA j flavor hstop shift S hS rem
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hmass : v * S.card ≤ K * s ^ 2 :=
    infraredReciprocal_normalized_mass A B n s cstar v V hB hn hs hc hv hvn hstop hA shift S hS
  cases rem with
  | false =>
    obtain ⟨U, W, hi, hU, hW⟩ := infraredDiscreteGram_bound S _ v (C₀ / s) hv
      (shellMultiplier D j flavor) (fun z _ => hb₀ j flavor _)
    have hb : v * S.card * (C₀ / s) ≤ K * (C₀ + C₁) * s := by
      calc
        _ ≤ (K * s ^ 2) * (C₀ / s) := mul_le_mul_of_nonneg_right hmass (by positivity)
        _ = K * C₀ * s := by field_simp
        _ ≤ _ := by gcongr; linarith
    exact ⟨U, W, hi, fun x => by simpa only [Bool.false_eq_true, ↓reduceIte, pow_one] using (hU x).trans hb,
      fun y => by simpa only [Bool.false_eq_true, ↓reduceIte, pow_one] using (hW y).trans hb⟩
  | true =>
    obtain ⟨U, W, hi, hU, hW⟩ := infraredDiscreteGram_bound S _ v C₁ hv
      (fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q)
      (fun z _ => hb₁ j flavor _)
    have hb : v * S.card * C₁ ≤ K * (C₀ + C₁) * s ^ 2 := by
      calc
        _ ≤ K * s ^ 2 * C₁ := mul_le_mul_of_nonneg_right hmass hC₁.le
        _ = K * C₁ * s ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith
    exact ⟨U, W, hi, fun x => (hU x).trans hb, fun y => (hW y).trans hb⟩

end TiltedIsing.Impl.RG
