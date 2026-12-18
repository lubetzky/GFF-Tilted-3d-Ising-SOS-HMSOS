-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedShell
public import TiltedIsing.Impl.RG.CriticalFlowCausalShells
import TiltedIsing.Impl.RG.CriticalFlowPhysicalShellReality
import Mathlib.Tactic

/-! # Momentum reflection of the running and terminal shell symbols -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ComplexConjugate

/-- Reflection conjugates the running shell, gated kinetic subtraction,
and terminal multiplier in the same reflected grid index. Real scalar
normalizations are required here as in the matched flow. On the
Brillouin boundary all three symbols vanish, so no choice of a
reciprocal representative at the cut is needed
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_reflectedGrid_causalSymbols
    (D : AdaptedInfraredCutoffData) (Γ : AddSubgroup (ℤ × ℤ))
    (θ : AddChar (ℤ × ℤ) ℂ) (w : Fin 2) (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)
    (j : ℕ) (Z z : ℝ) :
    let q := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ) (w, χ)
    let w' := criticalFermiExchange w
    let q' := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist D.shell.p θ⁻¹) (w', χ⁻¹)
    let cutoff := adaptedInfraredCutoff D j
    let L := linearDispersion D.shell
    let R u x := localDispersion D.shell u x - L u x
    let correction u x := if cutoff x = 0 then 0 else -(z : ℂ) * L u x
    let terminal u x := (Z : ℂ) * ((cutoff x : ℂ) / ((Z : ℂ) * L u x + R u x))
    criticalAbsorbedShell D j Z z false w' q' =
      conj (criticalAbsorbedShell D j Z z false w q) ∧
    correction w' q' = conj (correction w q) ∧
    terminal w' q' = conj (terminal w q) := by
  intro q w' q' cutoff L R correction terminal
  obtain ⟨hnorm, hreflect⟩ := lastMode_ultravioletReflectedGrid_momentum D Γ θ w χ
  by_cases hq : ‖q‖ < Real.pi
  · rw [show q' = -q from hreflect hq]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [criticalAbsorbedShell, w', Complex.ofReal_add, Complex.ofReal_one] using
        criticalRunningMultiplier_reflect D j w Z (1 + z) z false q
    · simp only [correction, cutoff, L, w', adaptedInfraredCutoff_even,
        criticalLinearDispersion_reflect]
      split_ifs <;> simp
    · simp [terminal, cutoff, L, R, w', adaptedInfraredCutoff_even,
        criticalLinearDispersion_reflect, criticalLocalDispersion_reflect]
  · have hz (k : ℕ) (x : ℝ × ℝ) (hx : Real.pi ≤ ‖x‖) : adaptedInfraredCutoff D k x = 0 := by
      apply (lastMode_adaptedCutoff_bounds D k x).2.2
      have hs := mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell k)
        (show 0 ≤ 2 * ‖D.A.symm.toContinuousLinearMap‖ by positivity)
      exact hs.trans_lt ((lastMode_adaptedCutoff_radius_lt_pi D).trans_le hx)
    have hq' : Real.pi ≤ ‖q'‖ := hnorm.symm ▸ le_of_not_gt hq
    simp [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff,
      correction, terminal, cutoff, hz _ q (le_of_not_gt hq), hz _ q' hq']

end TiltedIsing.Impl.Transfer
