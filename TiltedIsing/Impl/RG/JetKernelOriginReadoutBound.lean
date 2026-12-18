-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCoefficientMass
public import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # Quantitative constant components of the local readout

§5.4.1 [`sec:infrared-scales`]. These estimates concern the
constant quadratic and quartic symbol jets, with the complete
factorial normalization retained.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The true constant symbol is controlled by the corresponding
dimensionless degree coefficient of the full norm. -/
theorem JetKernel.FiniteAt.symbol_zero_bound {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) :
    (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      ‖K.symbol (n + 1) α 0‖ ≤
        (Nat.factorial (n + 2) : ℝ) * (K.normAt κ ρ s).toReal := by
  let a : Fin (n + 2) → JetLeg := fun i => (α i, JetMultiIndex.zero)
  have hw := hK.weighted_summable hρ hs n a
  have hp := hK.pinned_summable hκ hρ hs n a
  have hb : ‖K.symbol (n + 1) α 0‖ ≤
      ∑' x : RGAnchoredPositionTuple (n + 1),
        ‖K.value (n + 2) a x.val‖ *
          (s ^ jetWordOrder a * jetPositionWeight κ s x.val) := by
    rw [K.symbol_at_zero]
    calc
      _ ≤ ∑' x : RGAnchoredPositionTuple (n + 1), ‖K.value (n + 2) a x.val‖ :=
        norm_tsum_le_tsum_norm hp
      _ ≤ _ := hp.tsum_le_tsum (fun x => by
        have he : 1 ≤ jetPositionWeight κ s x.val :=
          Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
        have hz : jetWordOrder a = 0 := by
          simp [a, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
        rw [hz, pow_zero, one_mul]
        exact le_mul_of_one_le_right (norm_nonneg _) he) hw
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    (hK.weighted_mass_le hρ hs n a)

/-- The dimensionless quadratic constant costs exactly the factorial 2. -/
theorem JetKernel.FiniteAt.localReadout_nu_bound {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (w : Fin 2) :
    ρ ^ 2 * ‖(K.localReadout s).nu w‖ ≤ 2 * (K.normAt κ ρ s).toReal := by
  have hh := hK.symbol_zero_bound hκ hρ hs 0 (jetQuadraticLabels w)
  norm_num only [Nat.zero_add, Nat.cast_ofNat, Nat.factorial, Nat.cast_one,
    Nat.reduceMul, show (2 : ℝ) / 2 - 2 = -1 by norm_num, Real.rpow_neg_one] at hh
  have he : ρ ^ 2 * ‖(K.localReadout s).nu w‖ =
      (ρ ^ 2 * s⁻¹) * ‖K.symbol 1 (jetQuadraticLabels w) 0‖ := by
    simp only [localReadout, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    ring
  rw [he]
  exact hh

/-- The constant quartic coefficient costs exactly the factorial 24. -/
theorem JetKernel.FiniteAt.localReadout_quartic_bound {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    ρ ^ 4 * ‖(K.localReadout s).quartic‖ ≤ 24 * (K.normAt κ ρ s).toReal := by
  have hh := hK.symbol_zero_bound hκ hρ hs 2 id
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.factorial, Nat.cast_one,
    Nat.reduceMul, show (4 : ℝ) / 2 - 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hh
  exact hh

end TiltedIsing.Impl.RG
