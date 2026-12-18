-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import Mathlib.Tactic

/-! # Conjugation of the physical boundary character -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter Dimers
open scoped Classical ENNReal ComplexConjugate

private theorem ultraviolet_modeGauge_eq_inv (y : Fin 3 → ℂ) (hy : ‖y 2‖ = 1) :
    torusFirstStepModeGauge y = (y 2)⁻¹ := by
  have h := Complex.norm_mul_exp_arg_mul_I (y 2)
  have hy' : Complex.exp ((y 2).arg * Complex.I) = y 2 := by simpa [hy] using h
  calc
    torusFirstStepModeGauge y = Complex.exp (-((y 2).arg * Complex.I)) := by
      unfold torusFirstStepModeGauge
      congr 1
      ring
    _ = (y 2)⁻¹ := by rw [Complex.exp_neg, hy']

/-- Conjugating the two orientation variables inverts the physical
boundary character on the whole lattice, including tilted periods
(§5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_ultravioletOrientationCharacter_conj
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1) :
    torusFirstStepOrientationCharacter (fun i => conj (y i)) =
      (torusFirstStepOrientationCharacter y)⁻¹ := by
  have h₂' : ‖conj (y 2)‖ = 1 := by simpa only [Complex.norm_conj] using h₂
  have h' := torusFirstStepOrientationCharacter_generators (fun i => conj (y i))
    (by simp [h₀]) (by simpa only [Complex.norm_conj] using h₁) h₂'
  have h := torusFirstStepOrientationCharacter_generators y h₀ h₁ h₂
  rw [ultraviolet_modeGauge_eq_inv _ h₂'] at h'
  rw [ultraviolet_modeGauge_eq_inv _ h₂] at h
  apply AddChar.ext
  intro x
  have hx : x = x.1 • ((1, 0) : ℤ × ℤ) + x.2 • ((0, 1) : ℤ × ℤ) := by
    ext <;> simp
  have hgen (e : ℤ × ℤ) (i : Fin 3) (hi : ‖y i‖ = 1)
      (ha : torusFirstStepOrientationCharacter (fun i => conj (y i)) e =
        (conj (y 2))⁻¹ * conj (y i))
      (hb : torusFirstStepOrientationCharacter y e = (y 2)⁻¹ * y i) :
      torusFirstStepOrientationCharacter (fun i => conj (y i)) e =
        ((torusFirstStepOrientationCharacter y)⁻¹) e := by
    rw [ha, AddChar.inv_apply', hb, ← Complex.inv_eq_conj h₂, ← Complex.inv_eq_conj hi, mul_inv]
  have h₀' : ‖y 0‖ = 1 := by simp [h₀]
  conv => lhs; rw [hx]
  conv => rhs; rw [hx]
  simp only [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow,
    hgen _ _ h₁ h'.1 h.1, hgen _ _ h₀' h'.2 h.2]

end TiltedIsing.Impl.Transfer

end
