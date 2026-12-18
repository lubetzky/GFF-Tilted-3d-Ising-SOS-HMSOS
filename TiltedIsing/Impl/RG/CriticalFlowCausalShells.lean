-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalWickStep
public import TiltedIsing.Impl.RG.CriticalFlowDefs
import Mathlib.Tactic

/-! # Integration-step indexing for scalar absorption 

The annulus cut out by χ_j − χ_{j+1} is integrated at step j+1.
Its scalar was computed by step j. The exceptional first step is
specified by its matching covariance.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The shell in the fields normalized by Z_{j+1}, before step j+1.
The factor 1+z is the change from Z_j to Z_{j+1}. -/
@[expose] noncomputable def criticalAbsorbedShell
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ) (reference : Bool) :
    Fin 2 → (ℝ × ℝ) → ℂ :=
  fun w => jetWickAdaptedRunningMultiplier D j w
    (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ))
    Z (1 + (z : ℂ)) reference

/-- The Fourier multiplier in normalized fields is the unnormalized
absorbed shell of §5.4.2 [`sec:critical-flow`] times the new field normalization. -/
theorem criticalAbsorbedShell_formula
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ) (hZ : Z ≠ 0)
    (reference : Bool) (w : Fin 2) (q : ℝ × ℝ) :
    criticalAbsorbedShell D j Z z reference w q =
      ((Z * (1 + z) : ℝ) : ℂ) *
        ((adaptedInfraredShellCutoff D j q : ℂ) /
          ((Z : ℂ) * (1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
            linearDispersion D.shell w q +
            if reference then 0 else localDispersion D.shell w q - linearDispersion D.shell w q)) := by
  have hZ' : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ
  have hmul (a : ℂ) : (Z : ℂ) * ((Z : ℂ) * a)⁻¹ = a⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_comm (Z : ℂ) a⁻¹, mul_assoc,
      mul_inv_cancel₀ hZ', mul_one]
  cases reference
  · simp only [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, Bool.false_eq_true, ite_false, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one]
    rw [mul_assoc (Z : ℂ) (1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ))
      (linearDispersion D.shell w q)]
    set A := (1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) *
      linearDispersion D.shell w q
    set E := localDispersion D.shell w q - linearDispersion D.shell w q
    have he : (Z : ℂ) * A + E = (Z : ℂ) * (A + E / Z) := by
      field_simp
    rw [he, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination -((1 + (z : ℂ)) * (adaptedInfraredShellCutoff D j q : ℂ)) *
      hmul (A + E / Z)
  · simp only [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, ite_true,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, add_zero]
    rw [mul_assoc (Z : ℂ), div_eq_mul_inv, div_eq_mul_inv]
    linear_combination -((1 + (z : ℂ)) * (adaptedInfraredShellCutoff D j q : ℂ)) *
      hmul ((1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) * linearDispersion D.shell w q)

/-- The boundary covariance is independent of the infrared history.
Every later shell uses only scalar data already computed. -/
@[expose] noncomputable def criticalCausalShells
    (D : AdaptedInfraredCutoffData)
    (initial : Fin 2 → (ℝ × ℝ) → ℂ) (z Z : ℕ → ℝ) (reference : Bool) :
    SourceRGNormalizedShells
  | 0 => initial
  | j + 1 => criticalAbsorbedShell D j (Z j) (z (j + 1)) reference

/-- Step j cannot depend on a normalization jet computed at step j. -/
theorem criticalCausalShells_congr_prefix
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    {z z' Z Z' : ℕ → ℝ} (reference : Bool) (j : ℕ)
    (hz : ∀ k ≤ j, z k = z' k) (hZ : ∀ k ≤ j, Z k = Z' k) :
    criticalCausalShells D initial z Z reference j =
      criticalCausalShells D initial z' Z' reference j := by
  cases j with
  | zero => rfl
  | succ k => simp only [criticalCausalShells, hz _ le_rfl, hZ _ (Nat.le_succ k)]

/-- Each absorbed shell preserves physical reality in the signed Wick step. -/
theorem sourceRGGaussianStep_physicalReal_causal_succ
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (z Z : ℕ → ℝ) (reference : Bool) (j : ℕ) (V : JetKernel D.shell.p)
    (hV : V.PhysicalReal) :
    (sourceRGGaussianStep D
      (fun k => criticalCausalShells D initial z Z reference (k + 1)) j V).PhysicalReal := by
  apply sourceRGGaussianStep_physicalReal D j (Z j) (1 + z (j + 1)) (z (j + 1))
    reference _ _ V hV
  change criticalAbsorbedShell D j (Z j) (z (j + 1)) reference = _
  unfold criticalAbsorbedShell
  push_cast
  rfl

end TiltedIsing.Impl.RG
