-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOriginReadoutBound
public import TiltedIsing.Impl.RG.JetKernelSlopeFactors
public import TiltedIsing.Impl.RG.JetKernelSlopeSeriesBound
import Mathlib.Tactic

/-! # The slope components of the local-readout inequality

§5.4.1 [`sec:infrared-scales`]. The constant is chosen before
the kernel, degree reserve, and scale. It depends only on the fixed
positive spatial-weight parameter.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The four actual symbol slopes are bounded by the full kernel norm.
All first-moment summability premises are derived from C4. -/
theorem jetLocalReadout_slope_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (ρ s : ℝ),
      K.FiniteAt κ ρ s → 0 < ρ → 0 < s → ∀ w a : Fin 2,
        ρ ^ 2 * ‖(K.localReadout s).slope w a‖ ≤ B * (K.normAt κ ρ s).toReal := by
  obtain ⟨C, hC, hmoment⟩ := jetQuadraticFourierDirection_weight_bound κ hκ
  let M := Fintype.card (Fin 2 → JetMultiIndex)
  have hM : (0 : ℝ) < M := by
    dsimp [M]
    exact_mod_cast Fintype.card_pos_iff.mpr
      (show Nonempty (Fin 2 → JetMultiIndex) from ⟨fun _ => JetMultiIndex.zero⟩)
  refine ⟨M * (2 * (C + 1)), by positivity, ?_⟩
  intro p K ρ s hK hρ hs w a
  let α := jetQuadraticLabels w
  let q : Fin 2 → ℝ × ℝ := fun _ => jetMomentumBasis a
  let T := fun m : Fin 2 → JetMultiIndex =>
    ((∑' x : RGAnchoredPositionTuple 1,
        K.value 2 (fun i => (α i, m i)) x.val *
          (Complex.I * (jetFourierDirection α q x.val : ℂ))) *
        (0 : ℂ) ^ (∑ i, (m i).order) +
      (∑' x : RGAnchoredPositionTuple 1,
        K.value 2 (fun i => (α i, m i)) x.val) *
        ((∑ i, (m i).order : ℕ) : ℂ) *
        (0 : ℂ) ^ ((∑ i, (m i).order) - 1)) * jetWordMultiplier α m q
  have he : (K.localReadout s).slope w a = ∑ m, T m :=
    (K.symbolLine_hasDerivAt_zero 1 α q
      (fun m => hK.pinned_summable hκ.le hρ hs 0 (fun i => (α i, m i)))
      (fun m => hK.fourier_moment_summable hκ hρ hs 0 (fun i => (α i, m i)) q)).deriv
  have hb (m : Fin 2 → JetMultiIndex) :
      ρ ^ 2 * ‖T m‖ ≤ (2 * (C + 1)) * (K.normAt κ ρ s).toReal := by
    let b : Fin 2 → JetLeg := fun i => (α i, m i)
    have hw := hK.weighted_summable hρ hs 0 b
    have hw' : Summable (fun x : RGAnchoredPositionTuple 1 =>
        ‖K.value 2 b x.val‖ * jetPositionWeight κ s x.val) := by
      convert hw.mul_right (s ^ jetWordOrder b)⁻¹ using 1
      funext x
      field_simp
    have hh := jetFourierJet_first_bound
      (fun x : RGAnchoredPositionTuple 1 => K.value 2 b x.val)
      (fun x => jetFourierDirection α q x.val)
      (fun x => jetPositionWeight κ s x.val) s C hs hC.le
      (fun x => Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _)))
      (fun x => hmoment s hs α a x)
      (hK.pinned_summable hκ.le hρ hs 0 b)
      (hK.fourier_moment_summable hκ hρ hs 0 b q) hw'
      (∑ i, (m i).order) (jetWordMultiplier α m q)
      (jetWordMultiplier_basis_norm_le_one α m a)
    have hm := hK.weighted_mass_le hρ hs 0 b
    norm_num only [Nat.zero_add, Nat.cast_ofNat, Nat.factorial, Nat.cast_one,
      Nat.reduceMul, show (2 : ℝ) / 2 - 2 = -1 by norm_num, Real.rpow_neg_one] at hm
    calc
      _ ≤ ρ ^ 2 * (((C + 1) / s) *
          (∑' x : RGAnchoredPositionTuple 1, ‖K.value 2 b x.val‖ *
            (s ^ jetWordOrder b * jetPositionWeight κ s x.val))) :=
        mul_le_mul_of_nonneg_left hh (sq_nonneg ρ)
      _ = (C + 1) * ((ρ ^ 2 * s⁻¹) *
          (∑' x : RGAnchoredPositionTuple 1, ‖K.value 2 b x.val‖ *
            (s ^ jetWordOrder b * jetPositionWeight κ s x.val))) := by ring
      _ ≤ (C + 1) * (2 * (K.normAt κ ρ s).toReal) :=
        mul_le_mul_of_nonneg_left hm (by linarith)
      _ = _ := by ring
  rw [he]
  calc
    _ ≤ ρ ^ 2 * (∑ m, ‖T m‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg ρ)
    _ = ∑ m, ρ ^ 2 * ‖T m‖ := Finset.mul_sum ..
    _ ≤ ∑ _m : Fin 2 → JetMultiIndex,
        (2 * (C + 1)) * (K.normAt κ ρ s).toReal := Finset.sum_le_sum (fun m _ => hb m)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [M]; ring

end TiltedIsing.Impl.RG
