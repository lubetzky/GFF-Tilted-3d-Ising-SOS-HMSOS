-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerEstimate
import Mathlib.Tactic

/-! # From the resolved shell estimates to source shell summability -/

public section

namespace TiltedIsing.Impl.RG

/-- Spatial and Taylor inputs for the source-only kernels of the actual
producer. The two-source input resolves the merger scale before summation
(Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
structure CoefficientRgSourceShellInputs [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (C c r₀ : ℝ) : Prop where
  shellSymmetry : ∀ j m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
    W j m (e ∘ σ) = W j m e
  uvSymmetry : ∀ m (e : Fin m → CoefficientRgEdge) (σ : Equiv.Perm (Fin m)),
    Wuv m (e ∘ σ) = Wuv m e
  shellZero : ∀ j e, W j 0 e = 0
  uvZero : ∀ e, Wuv 0 e = 0
  pointwise : ∀ j m e, ‖W j m e‖ ≤
    C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))
  uvPointwise : ∀ m e, ‖Wuv m e‖ ≤
    C ^ m * Real.exp (-c * Real.sqrt (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e))
  merger : ∀ j e, ‖W j 2 e‖ ≤ C ^ 2 *
    ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
      ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))
  expansions : ∀ (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F), ‖A‖ < r₀ →
    (∀ j, HasSum
      (fun m => coefficientRgSourceTaylorSum m (fun e => W j m (fun i => (e i).1)) A)
      (sourceRGSourceOnlyScaleTerm D shells H V₀
        (coefficientRgFirstStepSourceField bulkKernel D.shell.p) j A)) ∧
    HasSum (fun m => coefficientRgSourceTaylorSum m (fun e => Wuv m (fun i => (e i).1)) A)
      (coefficientRgFirstStepUltravioletSource bulkKernel F A)

/-- The spatially resolved merger estimate supplies both sharper two-source
clauses of the shell statement. All the coefficients and expansions are
kept at the same matched flow, with one enlarged constant (Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem sourceShellSummability_of_shellInputs [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ}
    {Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ} {C c r₀ : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hr₀ : 0 < r₀)
    (h : CoefficientRgSourceShellInputs D shells H V₀ bulkKernel W Wuv C c r₀) :
    SourceShellSummabilityStatementAt D shells H V₀ bulkKernel := by
  obtain ⟨B, hB, htwo, huvTwo⟩ := coefficientRgTwoSourceShellBounds_of_mergerEstimate
    D.shell (fun j => W j 2) (Wuv 2) (pow_pos hC 2) hc h.merger (h.uvPointwise 2)
  have hC' : 0 < max C B := hC.trans_le (le_max_left _ _)
  have hpow (m : ℕ) : C ^ m ≤ max C B ^ m :=
    pow_le_pow_left₀ hC.le (le_max_left _ _) m
  have hexp (x : ℝ) : Real.exp (-c * Real.sqrt x) ≤ Real.exp (-(c / 2) * Real.sqrt x) :=
    Real.exp_le_exp.mpr (by linarith [mul_nonneg hc.le (Real.sqrt_nonneg x)])
  have hpoly (e : Fin 2 → CoefficientRgEdge) :
      0 ≤ (1 + infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) := by
    apply Real.rpow_nonneg
    have hs : 0 ≤ infraredScale D.shell 0 := by
      simpa [infraredScale] using D.shell.dStar.property.le
    linarith [mul_nonneg hs (coefficientRgEdgeTupleDiameter_nonneg e)]
  refine ⟨max C B, c / 2, r₀, hC', half_pos hc, hr₀, W, Wuv, h.shellSymmetry,
    h.uvSymmetry, h.shellZero, h.uvZero, ?_, ?_, ?_, ?_, h.expansions⟩
  · intro j m e
    exact (h.pointwise j m e).trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (hpow m) (Real.rpow_nonneg (by norm_num) _)) (hexp _)
      (Real.exp_pos _).le (by positivity))
  · intro j e
    exact (htwo j e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C B) (Real.rpow_nonneg (by norm_num) _))
        (hpoly e)) (Real.exp_pos _).le)
  · intro m e
    exact (h.uvPointwise m e).trans
      (mul_le_mul (hpow m) (hexp _) (Real.exp_pos _).le (pow_nonneg hC'.le m))
  · intro e
    exact (huvTwo e).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C B) (hpoly e)) (Real.exp_pos _).le)

/-! ## Statement

The input bundle uses the same coefficients of the ultraviolet term and
of each source-only shell in the summability statement. Its Taylor
field identifies their expansions with those of the actual producer.
The resolved two-source inequality is summed by the dyadic merger lemma.
The general and two-source bounds share the larger of the two constants
and the weakened exponential rate c/2. The conditional assembly leaves
the marked tree estimates and Taylor identification to prove for these
kernels.
-/

end TiltedIsing.Impl.RG
