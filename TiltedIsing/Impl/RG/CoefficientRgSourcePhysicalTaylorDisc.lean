-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceShellPhysicalTaylor
import Mathlib.Tactic

/-! # Taylor control with a radius for each finite source support -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The physical Taylor inputs with the finite-support radius in
Theorem 5.34 [`thm:bulk-source-functional`]; the proof of Theorem 5.34 [`thm:bulk-source-functional`]. The two spatial constants still precede
all source tuples. The fixed-radius input is the constant-function case. -/
@[expose] def CoefficientRgSourceShellPhysicalTaylorOn [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (C c : ℝ) (r : Finset CoefficientRgEdge → ℝ) : Prop :=
  let U := coefficientRgFirstStepUltravioletSource w
  let G (j : ℕ) (E : Finset CoefficientRgEdge) :=
    sourceRGSourceOnlyScaleTerm D g H V (F := E) (coefficientRgFirstStepSourceField w D.shell.p) j
  (∀ E, 0 < r E) ∧
  (∀ E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (U E) p 0 (ENNReal.ofReal (r E))) ∧
  (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G j E) p 0 (ENNReal.ofReal (r E))) ∧
  (∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤
    C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell j * coefficientRgEdgeTupleDiameter e))) ∧
  (∀ (m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout U e‖ ≤
    C ^ m * Real.exp (-c * Real.sqrt (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e))) ∧
  ∀ (j : ℕ) (e : Fin 2 → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout (G j) e‖ ≤ C ^ 2 *
    ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j - k) *
      ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (2 * k) *
      Real.exp (-c * Real.sqrt (infraredScale D.shell k * coefficientRgEdgeTupleDiameter e))

/-- A positive common Taylor radius gives the constant choice of support radii. -/
theorem coefficientRgSourceShellPhysicalTaylorOn_of_constantRadius
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {g : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V : JetKernel D.shell.p}
    {w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {C c r : ℝ} (hr : 0 < r)
    (h : CoefficientRgSourceShellPhysicalTaylorInputs D g H V w C c r) :
    CoefficientRgSourceShellPhysicalTaylorOn D g H V w C c (fun _ => r) :=
  ⟨fun _ => hr, h⟩

private theorem sourceTupleReadout_eq_on_of_powerSeries
    (G : (F : Finset CoefficientRgEdge) → CoefficientRgFiniteSource F → ℂ)
    {E : Finset CoefficientRgEdge} {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ}
    {r : ℝ≥0∞} (hG : HasFPowerSeriesOnBall (𝕜 := ℂ) (G E) p 0 r)
    (hcompat : ∀ {F} (_ : F ⊆ E) (A : CoefficientRgFiniteSource F),
      G F A = G E (coefficientRgSourceExtendTo F E A))
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
      coefficientRgSourceTaylorReadout (G E) e := by
  let F := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
  have hFE : F ⊆ E := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  let e₀ (i : Fin m) : F := ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  exact coefficientRgSourceTaylorReadout_eq_of_extension
    (coefficientRgSourceExtendTo F E) Metric.isOpen_eball (Metric.mem_eball_self hG.r_pos)
    hG.analyticOnNhd.contDiffOn_of_completeSpace (Filter.Eventually.of_forall (hcompat hFE))
    e₀ e (fun i => coefficientRgSourceExtendTo_single hFE (e₀ i))

/-- The chosen disc and the two pointwise Taylor bounds give the analytic
control on each finite support. Its radius is computed from the same
inputs at every sampled member (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem coefficientRgSourceTaylorControl_of_physicalTaylorOn
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {g : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V : JetKernel D.shell.p}
    {w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {C c : ℝ} {r : Finset CoefficientRgEdge → ℝ} (hC : 0 < C) (hc : 0 ≤ c)
    (h : CoefficientRgSourceShellPhysicalTaylorOn D g H V w C c r)
    (E : Finset CoefficientRgEdge) :
    ∃ T : CoefficientRgSourceTaylorControl E
        (coefficientRgFirstStepUltravioletSource w E)
        (sourceRGSourceOnlyScaleTerm D g H V (coefficientRgFirstStepSourceField w D.shell.p)),
      T.C = C ∧ T.r₀ = r E ∧
      (∀ j m (e : Fin m → E), T.kernel j m e = coefficientRgSourceTupleReadout (fun F =>
        sourceRGSourceOnlyScaleTerm D g H V (F := F)
          (coefficientRgFirstStepSourceField w D.shell.p) j) (Subtype.val ∘ e)) ∧
      ∀ m (e : Fin m → E), T.uvKernel m e =
        coefficientRgSourceTupleReadout (coefficientRgFirstStepUltravioletSource w) (Subtype.val ∘ e) := by
  let U := coefficientRgFirstStepUltravioletSource w
  let G (j : ℕ) (F : Finset CoefficientRgEdge) :=
    sourceRGSourceOnlyScaleTerm D g H V (F := F) (coefficientRgFirstStepSourceField w D.shell.p) j
  obtain ⟨hr, hu, hg, hj, huv, _⟩ := h
  obtain ⟨pu, hpu⟩ := hu E
  choose pg hpg using fun j => hg j E
  have compat {F} (hFE : F ⊆ E) (A : CoefficientRgFiniteSource F) :=
    coefficientRgSourceOnly_terms_eq_of_extension D g H V w A (coefficientRgSourceExtendTo F E A)
      (coefficientRgSourceExtendTo_zeroExtension hFE A)
  have eu {m} (e : Fin m → E) :=
    sourceTupleReadout_eq_on_of_powerSeries U hpu (fun hFE A => (compat hFE A).1) e
  have eg (j) {m} (e : Fin m → E) :=
    sourceTupleReadout_eq_on_of_powerSeries (G j) (hpg j) (fun hFE A => (compat hFE A).2 j) e
  have hb {A : CoefficientRgFiniteSource E} (hA : ‖A‖ < r E) :
      A ∈ Metric.eball 0 (ENNReal.ofReal (r E)) := by
    rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
  exact ⟨{
    kernel := fun j _ e => coefficientRgSourceTupleReadout (G j) (Subtype.val ∘ e)
    uvKernel := fun _ e => coefficientRgSourceTupleReadout U (Subtype.val ∘ e)
    C := C
    C_pos := hC
    r₀ := r E
    r₀_pos := hr E
    kernel_bound := fun j m e => (hj j m _).trans
      (mul_exp_neg_sqrt_le (mul_nonneg (pow_nonneg hC.le m) (Real.rpow_nonneg (by norm_num) _)) hc)
    uvKernel_bound := fun m e => (huv m _).trans (mul_exp_neg_sqrt_le (pow_nonneg hC.le m) hc)
    kernel_zero := fun j e => by
      rw [eg j e]
      simp [coefficientRgSourceTaylorReadout, G, sourceRGSourceOnlyScaleTerm_firstStep_zero]
    uvKernel_zero := fun e => by
      rw [eu e]
      simp [coefficientRgSourceTaylorReadout, U, coefficientRgFirstStepUltravioletSource_zero]
    expansion := fun j A hA => by
      simpa only [eg j] using coefficientRgSourceTaylor_hasSum_of_powerSeries (hpg j) (hb hA)
    uvExpansion := fun A hA => by
      simpa only [eu] using coefficientRgSourceTaylor_hasSum_of_powerSeries hpu (hb hA) },
    rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end TiltedIsing.Impl.RG

end
