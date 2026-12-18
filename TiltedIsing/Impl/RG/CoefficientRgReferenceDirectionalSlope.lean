-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticReadoutAssembly
import Mathlib.Tactic

/-! # Directional derivatives of the signed quadratic symbol -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The actual diagonal quadratic symbol has the slope prescribed by
its two coordinate readouts in any real momentum direction. The proof
keeps the first spatial moment and both first-order leg multipliers
(§5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.FiniteAt.quadratic_symbolLine_deriv_eq_slope
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w : Fin 2) (q : ℝ × ℝ) :
    deriv (fun t : ℝ => K.symbol 1 (jetQuadraticLabels w) (fun _ => t • q)) 0 =
      (q.1 : ℂ) * (K.localReadout s).slope w 0 + (q.2 : ℂ) * (K.localReadout s).slope w 1 := by
  classical
  let α := jetQuadraticLabels w
  let U (m : Fin 2 → JetMultiIndex) (x : RGAnchoredPositionTuple 1) :=
    K.value 2 (fun i => (α i, m i)) x.val
  let W (m : Fin 2 → JetMultiIndex) (u : ℝ × ℝ) (x : RGAnchoredPositionTuple 1) :=
    U m x * (Complex.I * (jetFourierDirection α (fun _ => u) x.val : ℂ))
  let S (m : Fin 2 → JetMultiIndex) (u : ℝ × ℝ) :=
    ((∑' x, W m u x) * (0 : ℂ) ^ (∑ i, (m i).order) +
      (∑' x, U m x) * ((∑ i, (m i).order : ℕ) : ℂ) *
        (0 : ℂ) ^ ((∑ i, (m i).order) - 1)) * jetWordMultiplier α m (fun _ => u)
  have hD (u : ℝ × ℝ) :
      deriv (fun t : ℝ => K.symbol 1 α (fun _ => t • u)) 0 = ∑ m, S m u :=
    (K.symbolLine_hasDerivAt_zero 1 α (fun _ => u)
      (fun m => hK.pinned_summable hκ.le hρ hs 0 (fun i => (α i, m i)))
      (fun m => hK.fourier_moment_summable hκ hρ hs 0 (fun i => (α i, m i)) (fun _ => u))).deriv
  have hW (m : Fin 2 → JetMultiIndex) (u : ℝ × ℝ) : Summable (W m u) := by
    apply Summable.of_norm
    simpa only [W, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, U]
      using hK.fourier_moment_summable hκ hρ hs 0 (fun i => (α i, m i)) (fun _ => u)
  have hmoment (m : Fin 2 → JetMultiIndex) :
      ∑' x, W m q x =
        (q.1 : ℂ) * (∑' x, W m (1, 0) x) + (q.2 : ℂ) * (∑' x, W m (0, 1) x) := by
    have hp (x : RGAnchoredPositionTuple 1) :
        W m q x = (q.1 : ℂ) * W m (1, 0) x + (q.2 : ℂ) * W m (0, 1) x := by
      have hphase : jetFourierDirection α (fun _ => q) x.val =
          q.1 * jetFourierDirection α (fun _ => (1, 0)) x.val +
          q.2 * jetFourierDirection α (fun _ => (0, 1)) x.val := by
        simp [jetFourierDirection, Fin.sum_univ_two, momentumPairing]
        ring
      simp only [W, hphase, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    rw [tsum_congr hp, ((hW m (1, 0)).mul_left _).tsum_add ((hW m (0, 1)).mul_left _)]
    simp only [tsum_mul_left]
  have hS (m : Fin 2 → JetMultiIndex) :
      S m q = (q.1 : ℂ) * S m (1, 0) + (q.2 : ℂ) * S m (0, 1) := by
    by_cases hd : (m 0).order + (m 1).order ≤ 1
    · rcases jetQuadratic_derivative_word_cases m hd with rfl | rfl | rfl | rfl | rfl
      · simpa [S, JetMultiIndex.order, JetMultiIndex.zero, jetWordMultiplier, jetLegMultiplier]
          using hmoment ![JetMultiIndex.zero, JetMultiIndex.zero]
      all_goals
        fin_cases w <;> simp [S, α, Fin.sum_univ_two, JetMultiIndex.order,
          JetMultiIndex.zero, JetMultiIndex.unit, jetWordMultiplier, jetLegMultiplier,
          jetMomentumCoordinate, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, jetLabelSign] <;> ring
    · have h0 : (∑ i, (m i).order) ≠ 0 := by rw [Fin.sum_univ_two]; omega
      have h1 : (∑ i, (m i).order) - 1 ≠ 0 := by rw [Fin.sum_univ_two]; omega
      simp only [S, zero_pow h0, zero_pow h1, mul_zero, zero_mul, add_zero]
  change deriv (fun t : ℝ => K.symbol 1 α (fun _ => t • q)) 0 = _
  rw [hD q]
  change _ = (q.1 : ℂ) *
      deriv (fun t : ℝ => K.symbol 1 α (fun _ => t • ((1, 0) : ℝ × ℝ))) 0 +
    (q.2 : ℂ) * deriv (fun t : ℝ => K.symbol 1 α (fun _ => t • ((0, 1) : ℝ × ℝ))) 0
  simp only [hD, hS, Finset.sum_add_distrib, Finset.mul_sum]

end TiltedIsing.Impl.RG
