-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureDenominator
public import TiltedIsing.Impl.RG.InfraredCovarianceJetProduct
public import TiltedIsing.Impl.RG.InfraredCovarianceCoordinateFourier
import Mathlib.Tactic

/-! # Uniform reciprocal estimates under a small rescaled perturbation

The actual coordinate derivatives of the rescaled denominators in
the proof of Lemma 5.20 [`lem:running-curvature`]. The constants are selected before the functions and
the perturbation, so they are uniform in a prescribed history.
-/

public section
open scoped ContDiff Topology
namespace TiltedIsing.Impl.RG

/-- Coordinate directional derivatives are linear on smooth functions. -/
theorem runningDirectionalJet_add {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : ℝ × ℝ) (n : ℕ) :
    infraredDirectionalJet v n (fun q => f q + g q) =
      fun q => infraredDirectionalJet v n f q + infraredDirectionalJet v n g q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [infraredDirectionalJet, ih]
    funext q
    rw [fderiv_fun_add ((infraredDirectionalJet_contDiff v n hf).differentiable (by simp) q)
      ((infraredDirectionalJet_contDiff v n hg).differentiable (by simp) q)]
    rfl

/-- Constant complex multipliers commute with the actual derivatives. -/
theorem runningDirectionalJet_const_mul {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (v : ℝ × ℝ) (n : ℕ) :
    infraredDirectionalJet v n (fun q => c * f q) =
      fun q => c * infraredDirectionalJet v n f q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [infraredDirectionalJet, ih]
    funext q
    rw [fderiv_const_mul ((infraredDirectionalJet_contDiff v n hf).differentiable (by simp) q)]
    rfl

/-- Mixed coordinate derivatives of a sum. -/
theorem runningMultiPartial_add {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (a b : ℕ) (q : ℝ × ℝ) :
    shellMultiPartial (fun y => f y + g y) (a, b) q =
      shellMultiPartial f (a, b) q + shellMultiPartial g (a, b) q := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [runningDirectionalJet_add hf hg,
    runningDirectionalJet_add (infraredDirectionalJet_contDiff _ _ hf)
      (infraredDirectionalJet_contDiff _ _ hg)]

/-- Mixed coordinate derivatives of a constant multiple. -/
theorem runningMultiPartial_const_mul {f : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (a b : ℕ) (q : ℝ × ℝ) :
    shellMultiPartial (fun y => c * f y) (a, b) q =
      c * shellMultiPartial f (a, b) q := by
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  rw [runningDirectionalJet_const_mul hf,
    runningDirectionalJet_const_mul (infraredDirectionalJet_contDiff _ _ hf)]

/-- A real perturbation of size at most one preserves the Gevrey bounds
of the two summands. -/
theorem runningMultiPartial_add_mul_bound
    {l e : ℝ × ℝ → ℂ} (hl : ContDiff ℝ ∞ l) (he : ContDiff ℝ ∞ e)
    {A B R r : ℝ} (_hA : 0 ≤ A) (_hB : 0 ≤ B) (_hR : 0 ≤ R)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (q : ℝ × ℝ)
    (hjl : ∀ a b, ‖shellMultiPartial l (a, b) q‖ ≤
      A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2)
    (hje : ∀ a b, ‖shellMultiPartial e (a, b) q‖ ≤
      B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) (a b : ℕ) :
    ‖shellMultiPartial (fun y => l y + (r : ℂ) * e y) (a, b) q‖ ≤
      (A + B) * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  rw [runningMultiPartial_add hl (contDiff_const.mul he),
    runningMultiPartial_const_mul he]
  calc
    _ ≤ ‖shellMultiPartial l (a, b) q‖ + ‖(r : ℂ) * shellMultiPartial e (a, b) q‖ := norm_add_le _ _
    _ ≤ A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 +
        B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀]
      exact add_le_add (hjl a b) ((mul_le_of_le_one_left (norm_nonneg _) hr₁).trans (hje a b))
    _ = _ := by ring

/-- Uniform all-order reciprocal bounds for both the reference denominator
and its perturbed version, on any set where the lower bound holds.
The perturbation threshold and derivative constants depend only on the
displayed lower and Gevrey bounds. -/
theorem runningCurvature_inverse_uniform_jets
    (δ A B R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hR : 0 < R) :
    ∃ C S : ℝ, 0 < C ∧ 0 < S ∧
    ∀ (l e : ℝ × ℝ → ℂ), ContDiff ℝ ∞ l → ContDiff ℝ ∞ e →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r * B ≤ δ / 2 →
    ∀ q : ℝ × ℝ, δ ≤ ‖l q‖ →
      (∀ a b, ‖shellMultiPartial l (a, b) q‖ ≤
        A * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) →
      (∀ a b, ‖shellMultiPartial e (a, b) q‖ ≤
        B * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) →
    ∀ a b : ℕ,
      ‖shellMultiPartial (fun y => (l y)⁻¹) (a, b) q‖ ≤
        C * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 ∧
      ‖shellMultiPartial (fun y => (l y + (r : ℂ) * e y)⁻¹) (a, b) q‖ ≤
        C * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let d := δ / 2
  let T := A + B
  let S := 4 * R * (1 + d⁻¹ * T)
  have hd : 0 < d := half_pos hδ
  have hT : 0 < T := add_pos hA hB
  refine ⟨d⁻¹, S, by positivity, by dsimp [S]; positivity, ?_⟩
  intro l e hl he r hr₀ hr₁ hr q hq hjl hje a b
  let f := fun y => l y + (r : ℂ) * e y
  have hf : ContDiff ℝ ∞ f := hl.add (contDiff_const.mul he)
  have heq : ‖(r : ℂ) * e q‖ ≤ ‖l q‖ / 2 := by
    have he₀ := hje 0 0
    simp only [shellMultiPartial, shellPartialXIterate, shellPartialYIterate,
      Nat.zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] at he₀
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀]
    exact (mul_le_mul_of_nonneg_left he₀ hr₀).trans (hr.trans (by linarith))
  have hdf : d ≤ ‖f q‖ := by
    have hh := runningCurvature_denominator_lower (A := l q) (E := (r : ℂ) * e q)
      (t := 1) (by norm_num) (by norm_num) heq
    simpa [f] using (show d ≤ ‖l q‖ / 2 by dsimp [d]; linarith).trans hh
  have hdl : d ≤ ‖l q‖ := by dsimp [d]; linarith
  have hlj (u v : ℕ) : ‖shellMultiPartial l (u, v) q‖ ≤
      T * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
    (hjl u v).trans (by dsimp [T]; gcongr; linarith)
  have hfj := runningMultiPartial_add_mul_bound hl he hA.le hB.le hR.le hr₀ hr₁ q hjl hje
  have hi {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hdg : d ≤ ‖g q‖)
      (hjg : ∀ u v, ‖shellMultiPartial g (u, v) q‖ ≤
        T * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2) :
      ‖shellMultiPartial (fun y => (g y)⁻¹) (a, b) q‖ ≤
        d⁻¹ * S ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    let U := {y | g y ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun hg.continuous continuous_const
    have hmem : q ∈ U := norm_pos_iff.mp (hd.trans_le hdg)
    exact shellMultiPartial_inverse_gevreyTwo hU hg.contDiffOn (fun _ hy => hy)
      q hmem d T R hd hT hR hdg hjg a b
  exact ⟨hi hl hdl hlj, hi hf hdf hfj⟩

end TiltedIsing.Impl.RG
