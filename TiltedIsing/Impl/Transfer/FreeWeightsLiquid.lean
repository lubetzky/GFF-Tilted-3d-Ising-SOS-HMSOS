-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.FreeWeightRootClassification
import Mathlib.Tactic

/-! # The prescribed density weights as a liquid triangle

This module connects §5.5.3 [`sec:fixed-sector-limit`] to the existing liquid-symbol analysis.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG

/-- Sine weights before the source normalization `ω₁=1` (§5.5.3 [`sec:fixed-sector-limit`]). -/
noncomputable def densitySineWeight (ρ : OpenDensitySimplex) (i : Fin 3) : ℝ :=
  Real.sin (Real.pi * ρ.1 i)

theorem densitySineWeight_pos (ρ : OpenDensitySimplex) (i : Fin 3) :
    0 < densitySineWeight ρ i :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (ρ.2.1 i))
    (by nlinarith [openDensitySimplex_lt_one ρ i, Real.pi_pos])

private theorem sine_strict_triangle (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : a + b + c = Real.pi) :
    Real.sin a < Real.sin b + Real.sin c := by
  have hbπ : b < Real.pi := by linarith
  have hcπ : c < Real.pi := by linarith
  have hsb := Real.sin_pos_of_pos_of_lt_pi hb hbπ
  have hsc := Real.sin_pos_of_pos_of_lt_pi hc hcπ
  have hcb : Real.cos b < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) hbπ.le hb
  have hcc : Real.cos c < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0) hcπ.le hc
  have harg : b + c = Real.pi - a := by linarith
  have hid := Real.sin_add b c
  rw [harg, Real.sin_pi_sub] at hid
  nlinarith [mul_pos hsb (sub_pos.mpr hcc), mul_pos hsc (sub_pos.mpr hcb)]

/-- The sine weights satisfy all three strict triangle inequalities. -/
theorem densitySineWeight_triangle (ρ : OpenDensitySimplex) :
    densitySineWeight ρ 0 < densitySineWeight ρ 1 + densitySineWeight ρ 2 ∧
      densitySineWeight ρ 1 < densitySineWeight ρ 0 + densitySineWeight ρ 2 ∧
      densitySineWeight ρ 2 < densitySineWeight ρ 0 + densitySineWeight ρ 1 := by
  have hsum := ρ.2.2
  simp only [Fin.sum_univ_three] at hsum
  have hs : Real.pi * ρ.1 0 + Real.pi * ρ.1 1 + Real.pi * ρ.1 2 = Real.pi := by
    linear_combination Real.pi * hsum
  have hp (i : Fin 3) := mul_pos Real.pi_pos (ρ.2.1 i)
  exact ⟨sine_strict_triangle _ _ _ (hp 0) (hp 1) (hp 2) hs,
    sine_strict_triangle _ _ _ (hp 1) (hp 0) (hp 2) (by linarith),
    sine_strict_triangle _ _ _ (hp 2) (hp 0) (hp 1) (by linarith)⟩

/-- The maximum sine weight used only to match the existing liquid normalization. -/
noncomputable def densitySineMaximum (ρ : OpenDensitySimplex) : ℝ :=
  max (densitySineWeight ρ 0) (max (densitySineWeight ρ 1) (densitySineWeight ρ 2))

theorem densitySineMaximum_pos (ρ : OpenDensitySimplex) : 0 < densitySineMaximum ρ :=
  (densitySineWeight_pos ρ 0).trans_le (le_max_left _ _)

/-- The density triangle in the normalization of the liquid-symbol analysis.
Scaling all three weights does not change its zeros (§5.5.3 [`sec:fixed-sector-limit`]). -/
noncomputable def densityLiquidWeights (ρ : OpenDensitySimplex) : LiquidHoneycombWeights where
  a := densitySineWeight ρ 0 / densitySineMaximum ρ
  b := densitySineWeight ρ 1 / densitySineMaximum ρ
  c := densitySineWeight ρ 2 / densitySineMaximum ρ
  a_pos := div_pos (densitySineWeight_pos ρ 0) (densitySineMaximum_pos ρ)
  b_pos := div_pos (densitySineWeight_pos ρ 1) (densitySineMaximum_pos ρ)
  c_pos := div_pos (densitySineWeight_pos ρ 2) (densitySineMaximum_pos ρ)
  a_lt := by
    rw [← add_div]
    exact (div_lt_div_iff_of_pos_right (densitySineMaximum_pos ρ)).2
      (densitySineWeight_triangle ρ).1
  b_lt := by
    rw [← add_div]
    exact (div_lt_div_iff_of_pos_right (densitySineMaximum_pos ρ)).2
      (densitySineWeight_triangle ρ).2.1
  c_lt := by
    rw [← add_div]
    exact (div_lt_div_iff_of_pos_right (densitySineMaximum_pos ρ)).2
      (densitySineWeight_triangle ρ).2.2
  max_eq_one := by
    rw [max_div_div_right (densitySineMaximum_pos ρ).le,
      max_div_div_right (densitySineMaximum_pos ρ).le]
    exact div_self (ne_of_gt (densitySineMaximum_pos ρ))

/-- Exact scaling relation between the liquid symbol and the source free dispersion. -/
theorem densityLiquid_symbol (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    kasteleynSymbol (densityLiquidWeights ρ) k =
      ((densityLiquidWeights ρ).a : ℂ) * freeDispersion (freeWeights ρ) k := by
  have h₀ : (densitySineWeight ρ 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (densitySineWeight_pos ρ 0))
  simp only [kasteleynSymbol, densityLiquidWeights, freeDispersion, freeWeights,
    freeWeightsAtNonzero, densitySineWeight, Complex.ofReal_div]
  rw [show Complex.I * (k.1 : ℂ) = (k.1 : ℂ) * Complex.I by ring,
    show Complex.I * (k.2 : ℂ) = (k.2 : ℂ) * Complex.I by ring]
  dsimp [densitySineWeight] at h₀
  field_simp
  <;> ring

/-- The triangle roots of the analysis are exactly the prescribed density momenta. -/
theorem densityLiquid_roots (ρ : OpenDensitySimplex) :
    liquidRootPlus (densityLiquidWeights ρ) = freeFermiMomentum ρ ∧
      liquidRootMinus (densityLiquidWeights ρ) = -freeFermiMomentum ρ := by
  let w := densityLiquidWeights ρ
  let p := freeFermiMomentum ρ
  have hp := freeFermiMomentum_ranges ρ
  have hmem : p ∈ momentumSquare :=
    ⟨⟨by linarith [Real.pi_pos, hp.1.1], hp.1.2.le⟩,
      ⟨hp.2.1.le, by linarith [Real.pi_pos, hp.2.2]⟩⟩
  have hz : kasteleynSymbol w p = 0 := by
    rw [densityLiquid_symbol, (freeDispersion_prescribed_zeros ρ).1, mul_zero]
  have hcases := (kasteleynSymbol_zero_iff_liquidRoots w p hmem).mp hz
  have hplus : liquidRootPlus w = p := by
    rcases hcases with h | h
    · exact h.symm
    · have hθ := (liquidRootAngles_mem_Ioo w).1.1
      have hcoord := congrArg Prod.fst h
      change p.1 = -liquidRootAngle₁ w at hcoord
      have hpos : 0 < p.1 := hp.1.1
      linarith
  exact ⟨hplus, by
    calc liquidRootMinus w = -liquidRootPlus w := by
          ext <;> simp [liquidRootMinus, liquidRootPlus]
         _ = -p := congrArg Neg.neg hplus⟩

/-- Both prescribed zeros are simple in the existing real-Jacobian convention. -/
theorem densityLiquid_jacobian_ne_zero (ρ : OpenDensitySimplex) (p : ℝ × ℝ)
    (hp : p = freeFermiMomentum ρ ∨ p = -freeFermiMomentum ρ) :
    kasteleynJacobianDeterminant (densityLiquidWeights ρ) p ≠ 0 := by
  apply (kasteleynJacobianDeterminant_nonzero_at_root (densityLiquidWeights ρ) p _).2
  rw [(densityLiquid_roots ρ).1, (densityLiquid_roots ρ).2]
  exact hp

/-- A common local Euclidean linear lower bound at the two prescribed zeros, for each
density. Uniformity over a compact family of densities is a further step. -/
theorem freeDispersion_local_lower (ρ : OpenDensitySimplex) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧
      ∀ p : ℝ × ℝ, p = freeFermiMomentum ρ ∨ p = -freeFermiMomentum ρ →
      ∀ q : ℝ × ℝ, momentumNorm q < r →
        c * momentumNorm q ≤ ‖freeDispersion (freeWeights ρ) (p + q)‖ := by
  let w := densityLiquidWeights ρ
  obtain ⟨r, c, hr, hc, hb⟩ := (fatPattern_simpleZero_integrability w).2.2.2.1
  refine ⟨r, c / w.a, hr, div_pos hc w.a_pos, ?_⟩
  intro p hp q hq
  have hroot : p = liquidRootPlus w ∨ p = liquidRootMinus w := by
    rw [(densityLiquid_roots ρ).1, (densityLiquid_roots ρ).2]
    exact hp
  have h := hb p hroot q hq
  rw [densityLiquid_symbol, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos w.a_pos] at h
  rw [show c / w.a * momentumNorm q = (c * momentumNorm q) / w.a by ring]
  exact (div_le_iff₀ w.a_pos).2 (by simpa [mul_comm] using h)

end TiltedIsing.Impl.Transfer
