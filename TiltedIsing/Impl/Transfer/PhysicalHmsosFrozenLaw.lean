-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.RootingClasses
public import TiltedIsing.Frozen.Defs.HmsosLaw

/-! # Identification with the frozen physical law
§6.2.3 [`sec:hmsos-rooting`]: subtracting the deterministic minimal area changes no
normalized Gibbs law, at any real inverse temperature. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
noncomputable section
open scoped Classical

/-- The physical excess-energy law is the frozen HMSOS Gibbs law, including
all real inverse temperatures (§6.2.3 [`sec:hmsos-rooting`]). -/
theorem physicalHmsosLaw_eq_hmsosLaw (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    physicalHmsosLaw β n Θ₁ Θ₂ = TiltedIsing.hmsosLaw β n Θ₁ Θ₂ := by
  let b : ℝ := ((n : ℕ) : ℝ) * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ))
  let c : ENNReal := ENNReal.ofReal (Real.exp (β * b))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hw (H : ℤ × ℤ → ℤ) :
      ENNReal.ofReal (Real.exp (-β * (physicalHmsosExcessEnergy n Θ₁ Θ₂ H : ℝ))) =
        c * ENNReal.ofReal (Real.exp (-β * (TiltedIsing.sosEnergy n H : ℝ))) := by
    have he := physicalHmsosExcessEnergy_add_base n Θ₁ Θ₂ H
    have he' : (physicalHmsosExcessEnergy n Θ₁ Θ₂ H : ℝ) =
        (TiltedIsing.sosEnergy n H : ℝ) - b := by
      dsimp [b]
      exact_mod_cast (eq_sub_iff_add_eq.mpr he)
    rw [he',show -β * ((TiltedIsing.sosEnergy n H : ℝ) - b) =
      β * b + -β * (TiltedIsing.sosEnergy n H : ℝ) by ring,Real.exp_add]
    exact ENNReal.ofReal_mul (Real.exp_nonneg _)
  unfold physicalHmsosLaw TiltedIsing.hmsosLaw TiltedIsing.gibbsLaw
  rw [physicalHmsosRootedHeights_eq_frozen]
  simp_rw [hw,ENNReal.tsum_mul_left]
  ext A hA
  simp only [Measure.smul_apply, Measure.sum_apply _ hA, smul_eq_mul]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_inv (Or.inl hc) (Or.inl hct), ← mul_assoc, mul_comm _ c, ← mul_assoc,
    ENNReal.mul_inv_cancel hc hct, one_mul]

end
end TiltedIsing.Impl.Transfer
