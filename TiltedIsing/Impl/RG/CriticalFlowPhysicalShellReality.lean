-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import Mathlib.Tactic

/-! # Conjugation and flavor exchange for the normalized physical shells

The physical scalar absorption multiplier is even and real for a real
normalization jet. Reflection then exchanges the two flavors in both
the full shell and the pure linear reference shell. The reflection uses `D(-k) = conj D(k)` and the radial
cutoff `χ_j(q) = χ(Aq/s_j)` (§5.4.1 [`sec:infrared-scales`]); the shell multipliers are those of §5.4.2
[`sec:critical-flow`] before Lemma 5.20 [`lem:running-curvature`]; see also the proof of Theorem 5.25
[`thm:critical-flow-fixed-dispersion`].
-/

public section
open scoped ComplexConjugate
open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Exchange the two paired Fermi points without changing color. -/
@[expose] def criticalFermiExchange (w : Fin 2) : Fin 2 := 1 - w

/-- The pairing of the Fermi points and the dispersion reflection give
the conjugate-reflected nonlinear local symbols. -/
theorem criticalLocalDispersion_reflect
    (D : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    localDispersion D.shell (criticalFermiExchange w) (-q) =
      conj (localDispersion D.shell w q) := by
  have hp : D.shell.p (criticalFermiExchange w) = -D.shell.p w := by
    fin_cases w
    · change D.shell.p 1 = _
      exact D.opposite_zeros
    · change D.shell.p 0 = -D.shell.p 1
      rw [D.opposite_zeros, neg_neg]
  change D.shell.D (D.shell.p (criticalFermiExchange w) + -q) =
    conj (D.shell.D (D.shell.p w + q))
  rw [hp, ← neg_add]
  exact D.dispersion_reflection _

/-- The same reflection holds for the two linearized symbols. -/
theorem criticalLinearDispersion_reflect
    (D : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    linearDispersion D.shell (criticalFermiExchange w) (-q) =
      conj (linearDispersion D.shell w q) := by
  have hn (v : Fin 2) : linearDispersion D.shell v (-q) = -linearDispersion D.shell v q :=
    (D.shell.differential v).map_neg q
  rw [hn]
  fin_cases w
  · change -linearDispersion D.shell 1 q = _
    rw [D.linear_minus_reflection, neg_neg]
    rfl
  · change -linearDispersion D.shell 0 q = conj (linearDispersion D.shell 1 q)
    rw [D.linear_minus_reflection]
    change -linearDispersion D.shell 0 q = conj (-conj (linearDispersion D.shell 0 q))
    simp

/-- Both running quotients preserve the physical conjugation relation.
The shell uses the cutoff-dependent scalar factor at the same scale. -/
theorem criticalRunningMultiplier_reflect
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2)
    (Z c z : ℝ) (reference : Bool) (q : ℝ × ℝ) :
    let a := fun u => (1 + (z : ℂ) * (adaptedInfraredCutoff D j u : ℂ))
    jetWickAdaptedRunningMultiplier D j (criticalFermiExchange w) a Z c reference (-q) =
      conj (jetWickAdaptedRunningMultiplier D j w a Z c reference q) := by
  cases reference <;>
    simp [jetWickAdaptedRunningMultiplier, criticalLocalDispersion_reflect,
      criticalLinearDispersion_reflect, adaptedInfraredShellCutoff, adaptedInfraredCutoff_even]

/-- Momentum reflection in the inverse Fourier integral conjugates the
physical covariance at the same relative lattice position. -/
theorem criticalRunningCovariance_conj
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2)
    (Z c z : ℝ) (reference : Bool) (x : ℝ × ℝ) :
    let a := fun u => (1 + (z : ℂ) * (adaptedInfraredCutoff D j u : ℂ))
    shellInverseFourierInterpolation
      (jetWickAdaptedRunningMultiplier D j (criticalFermiExchange w) a Z c reference) x =
      conj (shellInverseFourierInterpolation
        (jetWickAdaptedRunningMultiplier D j w a Z c reference) x) := by
  dsimp only
  rw [shellInverseFourierInterpolation, shellInverseFourierInterpolation, RCLike.conj_smul,
    ← integral_conj, ← integral_neg_eq_self]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [map_mul, ← Complex.exp_conj, criticalRunningMultiplier_reflect]
  congr 1
  congr 1
  simp [momentumPairing]
  ring

/-- At a nonzero point of the linear shell with a nonzero cutoff, changing
the newly absorbed scalar from zero to one changes the shell itself. -/
theorem criticalRunningReferenceMultiplier_newJet_ne
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ)
    (hf : adaptedInfraredShellCutoff D j q ≠ 0)
    (hχ : adaptedInfraredCutoff D j q ≠ 0)
    (hχ' : 1 + adaptedInfraredCutoff D j q ≠ 0)
    (hL : linearDispersion D.shell w q ≠ 0) :
    jetWickAdaptedRunningMultiplier D j w (fun _ => 1) 1 1 true q ≠
      jetWickAdaptedRunningMultiplier D j w
        (fun u => 1 + (adaptedInfraredCutoff D j u : ℂ)) 1 1 true q := by
  have hfC : (adaptedInfraredShellCutoff D j q : ℂ) ≠ 0 := by exact_mod_cast hf
  have hχC : (adaptedInfraredCutoff D j q : ℂ) ≠ 0 := by exact_mod_cast hχ
  have hχC' : 1 + (adaptedInfraredCutoff D j q : ℂ) ≠ 0 := by exact_mod_cast hχ'
  simp only [jetWickAdaptedRunningMultiplier, ite_true, one_mul]
  intro he
  have hm := (div_eq_div_iff hL (mul_ne_zero hχC' hL)).mp he
  have hc := mul_left_cancel₀ hfC hm
  have hz : (adaptedInfraredCutoff D j q : ℂ) * linearDispersion D.shell w q = 0 := by
    linear_combination hc
  exact mul_ne_zero hχC hL hz

end TiltedIsing.Impl.RG
