-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureFourier
import Mathlib.Tactic

/-! # Source factors for running curvature

Here the quadratic factor is the actual Taylor remainder of the dispersion, and the linear factor is the actual tangent map multiplied
by the common source multiplier (Lemma 5.20 [`lem:running-curvature`]).
-/

public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- The common multiplier in rescaled coordinates. Its physical-coordinate
value on the `j`th shell is `a ((infraredScale D j)⁻¹ • q)`.
These are the nonvanishing and uniform rescaled Gevrey hypotheses in
Lemma 5.20 [`lem:running-curvature`]; no propagator estimate is assumed.
-/
@[expose] def RunningCurvatureMultiplierBounds (δ A R : ℝ)
    (a : ℝ × ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ q ∈ runningCurvatureAnnulus,
    δ ≤ ‖a q‖ ∧ ∀ u v, ‖shellMultiPartial a (u, v) q‖ ≤
      A * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2

/-- Source rescaled factors: the quadratic factor is `E(s_j u)/s_j²`,
where `E=D-L`, and the linear factor is `a(s_j u)L(u)`
(Lemma 5.20 [`lem:running-curvature`]; the proof of Lemma 5.20 [`lem:running-curvature`]). -/
@[expose] noncomputable def runningCurvatureSourceShell (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (a : ℝ × ℝ → ℂ) (r : ℝ) : RunningCurvatureShell where
  cut := fun q => (rescaledInfraredShellCutoff D j q : ℂ)
  linear := fun q => a q * linearDispersion D flavor q
  quadratic := normalizedRescaledDispersionRemainder D j flavor
  ratio := r

/-- The source hypotheses imply uniform bounds for all actual rescaled
factors. The constants precede the multiplier, shell, flavor and history.
In particular the normalized quadratic remainder estimate is proved from
the original dispersion, rather than introduced as a new source premise.
-/
theorem runningCurvatureSourceShell_uniform_bounds
    (D : InfraredShellData) (δ A R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hR : 0 < R) :
    ∃ d P B K T : ℝ, 0 < d ∧ 0 < P ∧ 0 < B ∧ 0 < K ∧ 0 < T ∧
    ∀ a : ℝ × ℝ → ℂ, RunningCurvatureMultiplierBounds δ A R a →
    ∀ j flavor r, 0 ≤ r → r ≤ 1 → r * B ≤ d / 2 →
      RunningCurvatureShellBounds d P B K T (runningCurvatureSourceShell D j flavor a r) := by
  obtain ⟨δl, hδl, hlower⟩ := linearDispersion_uniform_lower D
  obtain ⟨Al, hAl, hjl⟩ := linearDispersion_uniform_derivatives D
  obtain ⟨Ae, Re, hAe, hRe, hje⟩ := normalizedRescaledDispersionRemainder_uniform_derivatives D
  obtain ⟨hc, Ac, Rc, hAc, hRc, hjc⟩ := isGevreyTwo_ofReal
    (rescaledInfraredShellCutoff_isGevreyTwo D 0)
  let T := 2 * (R + Re + Rc + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hRT : R ≤ T := by dsimp [T]; linarith
  have hReT : Re ≤ T := by dsimp [T]; linarith
  have hRcT : Rc ≤ T := by dsimp [T]; linarith
  refine ⟨δ * δl, A * Al, Ae, Ac, T, by positivity, by positivity, hAe, hAc, hT, ?_⟩
  intro a ha j flavor r hr₀ hr₁ hr
  have hcut : (fun q => (rescaledInfraredShellCutoff D j q : ℂ)) =
      (fun q => (rescaledInfraredShellCutoff D 0 q : ℂ)) := by
    rw [rescaledInfraredShellCutoff_eq_zeroScale]
  have hcutSmooth : ContDiff ℝ ∞ (fun q => (rescaledInfraredShellCutoff D j q : ℂ)) := by
    rw [hcut]; exact hc
  refine ⟨hcutSmooth, ha.1.mul (D.differential flavor).contDiff,
    normalizedRescaledDispersionRemainder_contDiff D j flavor, ?_, ?_, ?_, hr₀, hr₁, hr⟩
  · intro q hq
    have hreal : rescaledInfraredShellCutoff D j q ≠ 0 := by
      change (rescaledInfraredShellCutoff D j q : ℂ) ≠ 0 at hq
      exact Complex.ofReal_ne_zero.mp hq
    have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
    have hwindow := infraredShellCutoff_ne_zero_implies_window D j
      (infraredScale D j • q) hreal
    have hnorm : momentumNorm (infraredScale D j • q) = infraredScale D j * momentumNorm q :=
      momentumNorm_scale q _ hs
    rw [infraredScale_succ, hnorm] at hwindow
    constructor <;> nlinarith [hwindow.1, hwindow.2]
  · intro q u v
    change ‖shellMultiPartial (fun y => (rescaledInfraredShellCutoff D j y : ℂ)) (u, v) q‖ ≤ _
    rw [hcut]
    exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hc.contDiffOn q
      (Set.mem_univ q) u v).trans ((hjc (u + v) q).trans (by gcongr))
  · intro q hq
    obtain ⟨haδ, haj⟩ := ha.2 q hq
    refine ⟨?_, ?_, ?_⟩
    · change δ * δl ≤ ‖a q * linearDispersion D flavor q‖
      rw [norm_mul]
      exact mul_le_mul haδ (hlower flavor q hq.1 hq.2) hδl.le (norm_nonneg _)
    · intro u v
      have hprod := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ ha.1.contDiffOn
        (D.differential flavor).contDiff.contDiffOn q (Set.mem_univ q) A Al
        (R + Re + Rc + 1) hA.le hAl.le (by positivity)
        (fun i k => (haj i k).trans (by gcongr; linarith))
        (fun i k => (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
          (D.differential flavor).contDiff.contDiffOn q (Set.mem_univ q) i k).trans
            ((hjl flavor q hq.2 (i + k)).trans (by
              have hh : 1 ≤ (R + Re + Rc + 1) ^ (i + k) := one_le_pow₀ (by linarith)
              nlinarith [show 0 ≤ Al * (Nat.factorial (i + k) : ℝ) ^ 2 by positivity]))) u v
      exact hprod
    · intro u v
      exact (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        (normalizedRescaledDispersionRemainder_contDiff D j flavor).contDiffOn q
        (Set.mem_univ q) u v).trans ((hje j flavor q hq.2 (u + v)).trans (by gcongr))

end TiltedIsing.Impl.RG
