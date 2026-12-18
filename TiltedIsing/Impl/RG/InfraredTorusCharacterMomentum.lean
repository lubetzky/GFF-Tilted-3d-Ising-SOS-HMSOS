-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusTwistedFourier
public import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-! # Momenta of the shifted quotient characters

The shifted reciprocal frequencies in the proof of Corollary 5.35 [`cor:infrared-torus`] are represented
inside the Brillouin square using the arguments of their values on the
two lattice generators. Their spectral coefficients are proved to be
the actual shell multiplier values.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Brillouin representative of a unitary lattice character, with the
negative sign in the Fourier transform convention of the source. -/
@[expose] noncomputable def infraredCharacterMomentum (α : AddChar (ℤ × ℤ) ℂ) : ℝ × ℝ :=
  (-(α (1, 0)).arg, -(α (0, 1)).arg)

/-- Every character momentum lies in the closed Brillouin square. -/
theorem infraredCharacterMomentum_mem (α : AddChar (ℤ × ℤ) ℂ) :
    |(infraredCharacterMomentum α).1| ≤ Real.pi ∧
      |(infraredCharacterMomentum α).2| ≤ Real.pi := by
  simpa only [infraredCharacterMomentum, abs_neg] using
    And.intro (Complex.abs_arg_le_pi (α (1, 0))) (Complex.abs_arg_le_pi (α (0, 1)))

/-- The character agrees with its plane wave on the entire integer
lattice, including negative coordinates. -/
theorem infraredCharacterMomentum_apply (α : AddChar (ℤ × ℤ) ℂ)
    (hα : ∀ x, ‖α x‖ = 1) (x : ℤ × ℤ) :
    α x = Complex.exp (-Complex.I *
      (momentumPairing (infraredCharacterMomentum α) (x.1, x.2) : ℂ)) := by
  have hx : x = x.1 • (1, 0) + x.2 • (0, 1) := by ext <;> simp
  have hunit (v : ℤ × ℤ) : Complex.exp ((α v).arg * Complex.I) = α v := by
    simpa only [hα, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (α v)
  calc
    α x = α (x.1 • (1, 0) + x.2 • (0, 1)) := congrArg α hx
    _ = α (1, 0) ^ x.1 * α (0, 1) ^ x.2 := by
      rw [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow]
    _ = Complex.exp ((x.1 : ℂ) * ((α (1, 0)).arg * Complex.I)) *
        Complex.exp ((x.2 : ℂ) * ((α (0, 1)).arg * Complex.I)) := by
      rw [Complex.exp_int_mul, Complex.exp_int_mul, hunit, hunit]
    _ = _ := by
      rw [← Complex.exp_add]
      congr 1
      simp only [infraredCharacterMomentum, momentumPairing, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_intCast]
      ring

/-- The shifted character on the full lattice. Restricting its negative
frequency to the period subgroup recovers the boundary character. -/
@[expose] noncomputable def infraredShiftedCharacter
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : AddChar (ℤ × ℤ) ℂ :=
  τ / χ.compAddMonoidHom (QuotientAddGroup.mk' Γ)

/-- The intrinsic spectral coefficient is the actual shell multiplier
at the corresponding shifted reciprocal momentum. -/
theorem shellCovariance_shifted_character_coefficient
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    (∑' x : ℤ × ℤ, τ x * shellCovariance D j flavor x *
      χ (-(x : (ℤ × ℤ) ⧸ Γ))) =
        shellMultiplier D j flavor (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) := by
  let α := infraredShiftedCharacter Γ τ χ
  have hα : ∀ x, ‖α x‖ = 1 := by
    intro x
    simp only [α, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
      map_neg, norm_mul, hτ, χ.norm_apply, mul_one]
  have he (x : ℤ × ℤ) :
      τ x * shellCovariance D j flavor x * χ (-(x : (ℤ × ℤ) ⧸ Γ)) =
        shellCovariance D j flavor x * Complex.exp
          (-Complex.I * (momentumPairing (infraredCharacterMomentum α) (x.1, x.2) : ℂ)) := by
    rw [← infraredCharacterMomentum_apply α hα x]
    change _ = shellCovariance D j flavor x *
      (τ x * χ ((QuotientAddGroup.mk' Γ) (-x)))
    simp only [map_neg, QuotientAddGroup.mk'_apply]
    ring
  simp_rw [he]
  exact shellCovariance_lattice_fourier D j flavor _ (infraredCharacterMomentum_mem α)

end TiltedIsing.Impl.RG
