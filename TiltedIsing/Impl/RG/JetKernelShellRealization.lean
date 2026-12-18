-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureMultipliers
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainderBounds
public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-!
# The actual shell multipliers satisfy (G3)

 (G3), §5.4.1 [`sec:infrared-scales`]; Lemma 5.20 [`lem:running-curvature`].
Support here is support of the actual Fourier multiplier, before any
position-space norm. The running full and reference multipliers are the
existing source quotients, including their common multiplier and Z.
Multiplying by derivative symbols or a field normalization cannot enlarge
support. The adapted covariance has the elliptical support |Aq|, whereas
the original shell coordinates have the circular support |q|.

No nonvanishing assumption on a denominator is needed for this support
identity: the numerator is zero off the shell even for total field division.
This does not assert the Gram or decay estimates for a singular denominator.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The actual cutoff is zero off its closed shell. -/
theorem jetShellCutoff_eq_zero_off_shell (D : InfraredShellData) (h : ℕ)
    (q : ℝ × ℝ) (hq : q ∉ infraredMomentumAnnulus D h) :
    infraredShellCutoff D h q = 0 := by
  by_contra hn
  have hw := infraredShellCutoff_ne_zero_implies_window D h q hn
  rw [infraredScale_succ] at hw
  exact hq ⟨hw.1, hw.2⟩

/-- (G3) once for the actual normalized full/reference pair of Lemma 5.20 [`lem:running-curvature`].
All multiplier and history variables are universal; no estimate is a premise. -/
theorem jetRunningShell_G3 (D : InfraredShellData) (h : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z : ℝ) :
    Function.support (runningCurvatureFullMultiplier D h w a Z) ⊆
      infraredMomentumAnnulus D h ∧
    Function.support (runningCurvatureReferenceMultiplier D h w a) ⊆
      infraredMomentumAnnulus D h := by
  constructor
  · intro q hq
    by_contra hn
    exact hq (by simp [runningCurvatureFullMultiplier,
      jetShellCutoff_eq_zero_off_shell D h q hn])
  · intro q hq
    by_contra hn
    exact hq (by simp [runningCurvatureReferenceMultiplier,
      jetShellCutoff_eq_zero_off_shell D h q hn])

/-- (G3) for the original source covariance, with both shell bounds. -/
theorem jetShell_G3 (D : InfraredShellData) (h : ℕ) (w : Fin 2) :
    Function.support (shellMultiplier D h w) ⊆ infraredMomentumAnnulus D h := by
  intro q hq
  by_contra hn
  exact hq (shellMultiplier_eq_zero_of_not_mem_annulus D h w q hn)

/-- (G3) for the actual adapted source covariance: s_h/2 ≤ |Aq| ≤ 2s_h. -/
theorem jetAdaptedShell_G3 (D : AdaptedInfraredCutoffData) (h : ℕ) (w : Fin 2) :
    Function.support (adaptedInfraredShellMultiplier D h w) ⊆
      {q | infraredScale D.shell h / 2 ≤ momentumNorm (D.A q) ∧
        momentumNorm (D.A q) ≤ 2 * infraredScale D.shell h} := by
  intro q hq
  by_contra hn
  exact hq (adaptedInfraredShellMultiplier_eq_zero_of_not_mem_annulus D h w q hn)

/-- Fourier derivative factors and scalar field normalization preserve
the full shell, including its lower bound. This applies to every jet order. -/
theorem jetShell_multiplier_support {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℂ}
    (hf : Function.support f ⊆ S) (b : ℝ × ℝ → ℂ) (c : ℂ) :
    Function.support (fun q => c * (b q * f q)) ⊆ S := by
  intro q hq
  apply hf
  intro hz
  exact hq (by simp [hz])

/-- The actual differentiated normalized full shell is band limited.
The two signed factors are precisely the external-leg derivative symbols. -/
theorem jetRunningShell_jets_G3 (D : InfraredShellData) (h : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z : ℝ) (α β : Fin 4) (m m' : JetMultiIndex) (c : ℂ) :
    Function.support (fun q => c *
      ((jetLegMultiplier α m q * jetLegMultiplier β m' q) *
        runningCurvatureFullMultiplier D h w a Z q)) ⊆ infraredMomentumAnnulus D h :=
  jetShell_multiplier_support (jetRunningShell_G3 D h w a Z).1 _ c

/-- The differentiated adapted shell keeps the exact elliptical band. -/
theorem jetAdaptedShell_jets_G3 (D : AdaptedInfraredCutoffData) (h : ℕ) (w : Fin 2)
    (α β : Fin 4) (m m' : JetMultiIndex) (c : ℂ) :
    Function.support (fun q => c *
      ((jetLegMultiplier α m q * jetLegMultiplier β m' q) *
        adaptedInfraredShellMultiplier D h w q)) ⊆
      {q | infraredScale D.shell h / 2 ≤ momentumNorm (D.A q) ∧
        momentumNorm (D.A q) ≤ 2 * infraredScale D.shell h} :=
  jetShell_multiplier_support (jetAdaptedShell_G3 D h w) _ c

/-- The adapted cutoff is the original cutoff in the actual A coordinates. -/
theorem jetAdaptedShellCutoff_eq (D : AdaptedInfraredCutoffData) (h : ℕ)
    (q : ℝ × ℝ) :
    adaptedInfraredShellCutoff D h q = infraredShellCutoff D.shell h (D.A q) := by
  simp only [adaptedInfraredShellCutoff, adaptedInfraredCutoff, map_smul,
    infraredShellCutoff, Prod.smul_mk, smul_eq_mul]
  congr 2 <;> ext <;> simp [mul_comm]

/-- Every denominator preserves the adapted shell support of the source
numerator. In particular this covers a L + E/Z with arbitrary history. -/
theorem jetAdaptedShell_quotient_G3 (D : AdaptedInfraredCutoffData) (h : ℕ)
    (den : ℝ × ℝ → ℂ) :
    Function.support (fun q => (adaptedInfraredShellCutoff D h q : ℂ) / den q) ⊆
      adaptedInfraredMomentumAnnulus D h := by
  intro q hq
  by_contra hn
  have hz : infraredShellCutoff D.shell h (D.A q) = 0 :=
    jetShellCutoff_eq_zero_off_shell D.shell h (D.A q) hn
  apply hq
  change (adaptedInfraredShellCutoff D h q : ℂ) / den q = 0
  rw [jetAdaptedShellCutoff_eq, hz]
  simp

/-- (G3) for both actual Lemma 5.20 [`lem:running-curvature`] quotients with the adapted cutoff.
The common history multiplier is expressed in physical coordinates here.
Both the upper and lower elliptical shell bounds are retained. -/
theorem jetAdaptedRunningShell_G3 (D : AdaptedInfraredCutoffData) (h : ℕ)
    (w : Fin 2) (a : ℝ × ℝ → ℂ) (Z : ℂ) :
    Function.support (fun q => (adaptedInfraredShellCutoff D h q : ℂ) /
      (a q * linearDispersion D.shell w q +
        (localDispersion D.shell w q - linearDispersion D.shell w q) / Z)) ⊆
      adaptedInfraredMomentumAnnulus D h ∧
    Function.support (fun q => (adaptedInfraredShellCutoff D h q : ℂ) /
      (a q * linearDispersion D.shell w q)) ⊆ adaptedInfraredMomentumAnnulus D h :=
  ⟨jetAdaptedShell_quotient_G3 D h _, jetAdaptedShell_quotient_G3 D h _⟩

end TiltedIsing.Impl.RG
