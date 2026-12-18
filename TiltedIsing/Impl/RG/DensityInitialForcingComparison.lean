-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySeparateInitialComparison

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Price the physical and reference initial terms separately, using only
the shell-zero physical source amplitude in the reference term. -/
theorem packet8_initialForcingComparison_of_bounds
    (D : AdaptedInfraredCutoffData) (g : ℝ) (ω : Fin 2) (j : ℕ)
    (f Γ₀ : ℂ) {A B M G d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hG : 0 ≤ G) (hd : 0 ≤ d)
    (hForcing : ‖f‖ ≤ A * d * decay (3 / 4) ^ j)
    (hSource : ‖Γ₀‖ ≤ M) (hCoupling : |g| ≤ G * d) :
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D ω)
    (∀ᶠ L : ℝ in atTop,
      ‖nativeInitialColumn D g w L j‖ ≤ B * |g| * decay (3 / 4) ^ j) →
    ∀ᶠ L : ℝ in atTop,
      ‖f - nativeInitialColumn D g w L j * Γ₀‖ ≤
        (A + B * G * M) * d * decay (1 / 4) ^ j := by
  intro w hInitial
  have hRate : decay (3 / 4) ≤ decay (1 / 4) := by
    unfold decay
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  filter_upwards [hInitial] with L hL
  have hPrice : B * |g| * decay (3 / 4) ^ j ≤ B * (G * d) * decay (3 / 4) ^ j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoupling hB)
      (pow_nonneg (decay_pos _).le _)
  calc
    _ ≤ ‖f‖ + ‖nativeInitialColumn D g w L j‖ * ‖Γ₀‖ := by
      simpa only [norm_mul] using norm_sub_le f (nativeInitialColumn D g w L j * Γ₀)
    _ ≤ A * d * decay (3 / 4) ^ j + (B * (G * d) * decay (3 / 4) ^ j) * M :=
      add_le_add hForcing (mul_le_mul (hL.trans hPrice) hSource (norm_nonneg _)
        (mul_nonneg (mul_nonneg hB (mul_nonneg hG hd)) (pow_nonneg (decay_pos _).le _)))
    _ = (A + B * G * M) * d * decay (3 / 4) ^ j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (decay_pos _).le hRate _) (by positivity)

end TiltedIsing.Impl.RG.Weak51
