-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalReadout
public import TiltedIsing.Impl.RG.JetKernelMoments
import Mathlib.Tactic

/-! # Uniform coordinate-line factors for the slope readout

§5.4.1 [`sec:infrared-scales`]. The source differentiates along
the same momentum direction on both quadratic legs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Unit coordinate momenta give derivative multipliers of norm at
most one, independently of the derivative word. -/
theorem jetLegMultiplier_basis_norm_le_one (α : Fin 4) (m : JetMultiIndex)
    (a : Fin 2) : ‖jetLegMultiplier α m (jetMomentumBasis a)‖ ≤ 1 := by
  unfold jetLegMultiplier
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun b _ => norm_nonneg _)
  intro b _
  rw [norm_pow]
  apply pow_le_one₀ (norm_nonneg _) _
  have hs : |jetLabelSign α| = 1 := by unfold jetLabelSign; split <;> norm_num
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, hs]
  fin_cases a <;> fin_cases b <;> norm_num [jetMomentumBasis, jetMomentumCoordinate]

/-- The product over any number of unit coordinate legs still costs
one; in particular it costs one on the two-leg readout line. -/
theorem jetWordMultiplier_basis_norm_le_one {n : ℕ} (α : Fin n → Fin 4)
    (m : Fin n → JetMultiIndex) (a : Fin 2) :
    ‖jetWordMultiplier α m (fun _ => jetMomentumBasis a)‖ ≤ 1 := by
  unfold jetWordMultiplier
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun i _ => jetLegMultiplier_basis_norm_le_one (α i) (m i) a)

/-- The sum of absolute momentum coordinates on the quadratic readout
line is exactly two. -/
theorem jetQuadraticBasis_coordinate_sum (a : Fin 2) :
    (∑ _i : Fin 2, (|(jetMomentumBasis a).1| + |(jetMomentumBasis a).2|)) = 2 := by
  fin_cases a <;> norm_num [jetMomentumBasis]

/-- A first derivative of the quadratic Fourier phase costs at most
twice the diameter. No degree-dependent moment constant is hidden. -/
theorem jetQuadraticFourierDirection_abs_le (α : Fin 2 → Fin 4)
    (a : Fin 2) (x : RGAnchoredPositionTuple 1) :
    |jetFourierDirection α (fun _ => jetMomentumBasis a) x.val| ≤
      2 * jetPositionDiameter x.val := by
  have hh := jetFourierDirection_abs_le α (fun _ => jetMomentumBasis a) x
  change |jetFourierDirection α (fun _ => jetMomentumBasis a) x.val| ≤
    (∑ _i : Fin 2, (|(jetMomentumBasis a).1| + |(jetMomentumBasis a).2|)) *
      jetPositionDiameter x.val at hh
  rw [jetQuadraticBasis_coordinate_sum] at hh
  exact hh

/-- W3 pays the first slope-readout moment uniformly in the scale. -/
theorem jetQuadraticFourierDirection_weight_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
      ∀ (α : Fin 2 → Fin 4) (a : Fin 2) (x : RGAnchoredPositionTuple 1),
        s * |jetFourierDirection α (fun _ => jetMomentumBasis a) x.val| ≤
          C * jetPositionWeight κ s x.val := by
  obtain ⟨C, hC, hb⟩ := jetPositionWeight_scale_moment κ hκ
  refine ⟨4 * C, by positivity, ?_⟩
  intro s hs α a x
  have hm := hb s (s / 2) hs (by positivity) (by linarith) 2 x.val 1 (by decide)
  have he : 1 ≤ jetPositionWeight κ (s / 2) x.val :=
    Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  have hd : (s / 2) * (jetPositionDiameter x.val : ℝ) ≤
      C * jetPositionWeight κ s x.val := by
    calc
      _ ≤ ((s / 2) * (jetPositionDiameter x.val : ℝ)) ^ 1 *
          jetPositionWeight κ (s / 2) x.val := by
        simpa only [pow_one] using le_mul_of_one_le_right (by positivity) he
      _ ≤ _ := hm
  have hv := mul_le_mul_of_nonneg_left (jetQuadraticFourierDirection_abs_le α a x) hs.le
  nlinarith

end TiltedIsing.Impl.RG
