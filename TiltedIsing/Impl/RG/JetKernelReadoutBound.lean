-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSlopeReadoutBound
public import TiltedIsing.Impl.RG.JetKernelLocalBound
public import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-! # The source local-readout inequality

§5.4.1 [`sec:infrared-scales`]. The readout is the symbol jet
defined in JetKernelLocalization, with no change of slope convention.
The first moments are paid by (W3). The constant is fixed before every
kernel, degree reserve, and scale.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Coordinate bounds imply the supremum bound on all seven local
coefficients. -/
theorem JetLocalCoefficients.magnitude_le_of_coefficients_le
    (l : JetLocalCoefficients) (B : ℝ) (hB : 0 ≤ B)
    (hnu : ∀ w, ‖l.nu w‖ ≤ B) (hv : ∀ w a, ‖l.slope w a‖ ≤ B)
    (hq : ‖l.quartic‖ ≤ B) : (l.magnitude : ℝ) ≤ B := by
  let B' : NNReal := ⟨B, hB⟩
  have hn : ∀ w, ‖l.nu w‖₊ ≤ B' := by
    intro w
    exact_mod_cast hnu w
  have hs : ∀ wa : Fin 2 × Fin 2, ‖l.slope wa.1 wa.2‖₊ ≤ B' := by
    intro wa
    exact_mod_cast hv wa.1 wa.2
  have hq' : ‖l.quartic‖₊ ≤ B' := by exact_mod_cast hq
  have hh : l.magnitude ≤ B' :=
    max_le (max_le (Finset.sup_le (fun w _ => hn w))
      (Finset.sup_le (fun wa _ => hs wa))) hq'
  exact_mod_cast hh

/-- The inequality in the ordinary scale norm, before the pre-trimming
comparison. The constant is independent of rho, s and U. -/
theorem jetLocalReadout_norm_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (ρ s : ℝ),
      1 ≤ ρ → 0 < s → K.FiniteAt κ ρ s →
      ENNReal.ofReal ((K.localReadout s).magnitude : ℝ) ≤
        ENNReal.ofReal (C * ρ⁻¹ ^ 2) * K.normAt κ ρ s := by
  obtain ⟨B, hB, hb⟩ := jetLocalReadout_slope_bound κ hκ
  let C := B + 24
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro p K ρ s hρ hs hK
  have hρ' : 0 < ρ := by linarith
  let N := (K.normAt κ ρ s).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hCn : 2 ≤ C := by dsimp [C]; linarith
  have hCs : B ≤ C := by dsimp [C]; linarith
  have hCq : 24 ≤ C := by dsimp [C]; linarith
  have hν (w : Fin 2) : ρ ^ 2 * ‖(K.localReadout s).nu w‖ ≤ C * N :=
    (hK.localReadout_nu_bound hκ.le hρ' hs w).trans
      (mul_le_mul_of_nonneg_right hCn hN)
  have hv (w a : Fin 2) : ρ ^ 2 * ‖(K.localReadout s).slope w a‖ ≤ C * N :=
    (hb p K ρ s hK hρ' hs w a).trans (mul_le_mul_of_nonneg_right hCs hN)
  have hq : ρ ^ 2 * ‖(K.localReadout s).quartic‖ ≤ C * N := by
    have hr : ρ ^ 2 ≤ ρ ^ 4 := by
      calc
        _ ≤ ρ ^ 2 * ρ ^ 2 := le_mul_of_one_le_right (sq_nonneg ρ) (one_le_pow₀ hρ)
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
      ((hK.localReadout_quartic_bound hκ.le hρ' hs).trans
        (mul_le_mul_of_nonneg_right hCq hN))
  have hbound (z : ℂ) (hz : ρ ^ 2 * ‖z‖ ≤ C * N) :
      ‖z‖ ≤ C * ρ⁻¹ ^ 2 * N := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hρ')).mpr (by simpa only [mul_comm] using hz)
    simpa only [div_eq_mul_inv, inv_pow, mul_assoc, mul_left_comm, mul_comm] using hh
  have hm := (K.localReadout s).magnitude_le_of_coefficients_le
    (C * ρ⁻¹ ^ 2 * N) (by positivity) (fun w => hbound _ (hν w))
    (fun w a => hbound _ (hv w a)) (hbound _ hq)
  calc
    _ ≤ ENNReal.ofReal (C * ρ⁻¹ ^ 2 * N) := ENNReal.ofReal_le_ofReal hm
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * ρ⁻¹ ^ 2)]
      rw [ENNReal.ofReal_toReal hK.ne]

/-- The next-scale readout is bounded by the current
pre-trimming norm, with C_L rho^(-2). This holds also when the
extended norm is infinite; finite norm is the analytic carrier. -/
theorem jetLocalReadout_pretrim_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (ρ s : ℝ),
      1 ≤ ρ → 0 < s →
      ENNReal.ofReal ((K.localReadout (s / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (C * ρ⁻¹ ^ 2) * K.pretrimNorm κ ρ s := by
  obtain ⟨C, hC, hb⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨C, hC, ?_⟩
  intro p K ρ s hρ hs
  by_cases ht : K.pretrimNorm κ ρ s = ⊤
  · have hc : ENNReal.ofReal (C * ρ⁻¹ ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      exact not_le.mpr (by positivity)
    simp only [ht, ENNReal.mul_top hc, le_top]
  · exact (hb p K ρ (s / 2) hρ (by positivity)
      (K.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le (lt_top_iff_ne_top.mpr ht))).trans
        (mul_le_mul_right (K.normAt_half_le_pretrimNorm κ ρ s hκ.le hs.le) _)

end TiltedIsing.Impl.RG
