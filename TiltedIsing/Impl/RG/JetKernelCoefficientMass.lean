-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNormSummability
import Mathlib.Tactic

/-! # Quantitative coefficient masses from the full jet norm

§5.4.1 [`sec:infrared-scales`]. The estimates retain the degree
factorial and the dimensional power when extracting a particular word.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The real weighted coefficient sum is exactly the finite sector
norm, rather than a separately assumed envelope. -/
theorem JetKernel.FiniteAt.ofReal_weighted_mass {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    ENNReal.ofReal (∑' x : RGAnchoredPositionTuple (n + 1),
      ‖K.value (n + 2) a x.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s x.val)) =
      K.sectorNorm κ s (n + 1) a := by
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
  simp only [add_zero]
  exact ENNReal.ofReal_tsum_of_nonneg (fun x => by
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le))
    (hK.weighted_summable hρ hs n a)

/-- Extracting one sector costs its displayed degree factorial. -/
theorem JetKernel.sectorNorm_le_factorial_mul_degreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    K.sectorNorm κ s (n + 1) a ≤
      (Nat.factorial (n + 2) : ENNReal) * K.degreeNorm κ s n := by
  unfold degreeNorm
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
  exact ENNReal.le_tsum a

/-- Quantitative C4: the full norm controls each actual weighted
coefficient series with the exact dimensional factor. -/
theorem JetKernel.FiniteAt.weighted_mass_le {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hρ : 0 < ρ) (hs : 0 < s) (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (∑' x : RGAnchoredPositionTuple (n + 1), ‖K.value (n + 2) a x.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s x.val)) ≤
      (Nat.factorial (n + 2) : ℝ) * (K.normAt κ ρ s).toReal := by
  have hd : ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      K.degreeNorm κ s n ≤ K.normAt κ ρ s := by
    unfold JetKernel.normAt
    exact ENNReal.le_tsum (f := fun j : ℕ =>
      ENNReal.ofReal (ρ ^ (j + 2) * s ^ ((j + 2 : ℝ) / 2 - 2)) *
        K.degreeNorm κ s j) n
  have hh : ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      K.sectorNorm κ s (n + 1) a ≤
      (Nat.factorial (n + 2) : ENNReal) * K.normAt κ ρ s := by
    calc
      _ ≤ ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          ((Nat.factorial (n + 2) : ENNReal) * K.degreeNorm κ s n) :=
        mul_le_mul_right (K.sectorNorm_le_factorial_mul_degreeNorm κ s n a) _
      _ = (Nat.factorial (n + 2) : ENNReal) *
          (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
            K.degreeNorm κ s n) := by ac_rfl
      _ ≤ _ := mul_le_mul_right hd _
  rw [← hK.ofReal_weighted_mass hρ hs n a] at hh
  have hm : 0 ≤ ∑' x : RGAnchoredPositionTuple (n + 1),
      ‖K.value (n + 2) a x.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s x.val) :=
    tsum_nonneg (fun x => mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le))
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) hK.ne) hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)), ENNReal.toReal_ofReal hm,
    ENNReal.toReal_natCast] using hr

end TiltedIsing.Impl.RG
