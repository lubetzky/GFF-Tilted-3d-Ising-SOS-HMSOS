-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShellProductImages

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- Rescaling both factors by the first shell scale leaves only the relative shell index. -/
theorem referenceLattice_shellProduct_rescale
    (χ : ReferenceLatticeProfile) (h j : ℤ) (ω : Bool) (q : ℝ × ℝ) :
    referenceLatticeShellProfilePropagator χ h ω q *
        referenceLatticeShellProfilePropagator χ j ω q =
      (((2 : ℝ) ^ (-h) : ℂ) ^ 2) *
        (referenceLatticeShellProfilePropagator χ 0 ω ((2 : ℝ) ^ (-h) • q) *
          referenceLatticeShellProfilePropagator χ (j - h) ω ((2 : ℝ) ^ (-h) • q)) := by
  rw [referenceLatticeShellProfilePropagator_rescale χ h ω q,
    referenceLatticeShellProfilePropagator_rescale χ j ω q,
    referenceLatticeShellProfilePropagator_rescale χ (j - h) ω]
  have hp : (2 : ℝ) ^ (-(j - h)) * (2 : ℝ) ^ (-h) = (2 : ℝ) ^ (-j) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1 <;> omega
  rw [smul_smul, hp]
  have hc : (((2 : ℝ) ^ (-(j - h)) : ℝ) : ℂ) *
      (((2 : ℝ) ^ (-h) : ℝ) : ℂ) = (((2 : ℝ) ^ (-j) : ℝ) : ℂ) := by
    exact_mod_cast hp
  simp only [← Complex.ofReal_zpow, neg_sub] at *
  rw [← hc]
  ring

/-- The inverse transform of a mixed shell product depends on scale only through
its spatial argument and the relative shell index. -/
theorem referenceLattice_shellProduct_inverseFourier_rescale
    (χ : ReferenceLatticeProfile) (h j : ℤ) (ω : Bool) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation
      (fun q => referenceLatticeShellProfilePropagator χ h ω q *
        referenceLatticeShellProfilePropagator χ j ω q) x =
    shellInverseFourierInterpolation
      (fun q => referenceLatticeShellProfilePropagator χ 0 ω q *
        referenceLatticeShellProfilePropagator χ (j - h) ω q)
      ((2 : ℝ) ^ h • x) := by
  let s : ℝ := (2 : ℝ) ^ (-h)
  let m : ℝ × ℝ → ℂ := fun q => referenceLatticeShellProfilePropagator χ 0 ω q *
    referenceLatticeShellProfilePropagator χ (j - h) ω q
  have hs : 0 < s := by dsimp [s]; positivity
  have hlin (c : ℂ) (f : ℝ × ℝ → ℂ) (y : ℝ × ℝ) :
      shellInverseFourierInterpolation (fun q => c * f q) y =
        c * shellInverseFourierInterpolation f y := by
    simp only [shellInverseFourierInterpolation, mul_assoc, MeasureTheory.integral_const_mul,
      RCLike.real_smul_eq_coe_mul]
    ring
  have hres := shellInverseFourierInterpolation_rescale m s hs (s⁻¹ • x)
  have harg : s • (s⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [harg] at hres
  have hprod : (fun q => referenceLatticeShellProfilePropagator χ h ω q *
      referenceLatticeShellProfilePropagator χ j ω q) =
      (fun q => (s : ℂ) * ((s : ℂ) * m (s • q))) := by
    funext q
    rw [referenceLattice_shellProduct_rescale]
    simp only [m, s, pow_two, mul_assoc, ← Complex.ofReal_zpow]
  rw [hprod, hlin]
  rw [← hres]
  have hinv : s⁻¹ = (2 : ℝ) ^ h := by
    dsimp [s]
    rw [← zpow_neg]
    congr 1
    omega
  rw [hinv]

/-- The mixed-shell Poisson images have a common unit-scale profile. -/
theorem referenceLattice_shellProduct_shifted_poisson_images_rescaled
    (χ : ReferenceLatticeProfile) (L : ℝ) (hL : 0 < L) (h j : ℤ)
    (ω : Bool) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (a : Fin 2 → ℝ) :
    (∑' z : ℤ × ℤ,
      referenceLatticeShellProfilePropagator χ h ω
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2)) *
      referenceLatticeShellProfilePropagator χ j ω
        ((2 * Real.pi / L) • referenceLatticeMatrixApply B (a 0 + z.1, a 1 + z.2))) =
    ∑' n : Fin 2 → ℤ,
      (((|B.det⁻¹| : ℝ) : ℂ) * (L : ℂ) ^ 2 * shellInverseFourierInterpolation
        (fun q => referenceLatticeShellProfilePropagator χ 0 ω q *
          referenceLatticeShellProfilePropagator χ (j - h) ω q)
        ((2 : ℝ) ^ h •
          (-(L • referenceLatticeMatrixApply (B⁻¹).transpose ((n 0 : ℝ), (n 1 : ℝ)))))) *
      UnitAddTorus.mFourier n (fun i => (a i : UnitAddCircle)) := by
  rw [referenceLattice_shellProduct_shifted_poisson_images χ L hL h j ω B hB a]
  apply tsum_congr
  intro n
  rw [referenceLattice_shellProduct_inverseFourier_rescale]

end TiltedIsing.Impl.RG
