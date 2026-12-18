-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceShellDischarge
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorSymmetry

/-! # Analytic inputs before symmetrizing the shell coefficients -/

public section

namespace TiltedIsing.Impl.RG

/-- The estimates and expansions that remain to be established on the
physical source flow after removing the label-order and constant-term
choices (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
structure CoefficientRgSourceShellAnalyticInputs [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ)
    (C c r₀ : ℝ) : Prop where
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

/-- The exact source-only and ultraviolet functions vanish at zero. Their
labeled coefficients can be symmetrized with unchanged Taylor polynomials
and spatial bounds. Thus neither symmetry nor the vanishing constant
coefficient needs a separate physical estimate (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceShellSummability_of_analyticInputs [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {shells : SourceRGNormalizedShells}
    {H : JetKernelPrescribedHistory} {V₀ : JetKernel D.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    {W : ℕ → (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ}
    {Wuv : (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ}
    {C c r₀ : ℝ} (hC : 0 < C) (hc : 0 < c) (hr₀ : 0 < r₀)
    (h : CoefficientRgSourceShellAnalyticInputs D shells H V₀ bulkKernel W Wuv C c r₀) :
    SourceShellSummabilityStatementAt D shells H V₀ bulkKernel := by
  let F₀ : Finset CoefficientRgEdge := ∅
  let e₀ : Fin 0 → F₀ := fun i => Fin.elim0 i
  have hAtZero := h.expansions F₀ 0 (by simpa only [norm_zero] using hr₀)
  have hz (j : ℕ) (e : Fin 0 → CoefficientRgEdge) : W j 0 e = 0 := by
    have hs := hAtZero.1 j
    rw [sourceRGSourceOnlyScaleTerm_firstStep_zero] at hs
    have he := coefficientRgSourceTaylor_degreeZero_eq_zero_of_hasSum _ hs e₀
    exact (Subsingleton.elim (fun i => (e₀ i).1) e) ▸ he
  have huv (e : Fin 0 → CoefficientRgEdge) : Wuv 0 e = 0 := by
    have hs := hAtZero.2
    rw [coefficientRgFirstStepUltravioletSource_zero] at hs
    have he := coefficientRgSourceTaylor_degreeZero_eq_zero_of_hasSum _ hs e₀
    exact (Subsingleton.elim (fun i => (e₀ i).1) e) ▸ he
  apply sourceShellSummability_of_shellInputs
    (W := fun j m => coefficientRgSymmetricSourceKernel (W j m))
    (Wuv := fun m => coefficientRgSymmetricSourceKernel (Wuv m)) hC hc hr₀
  refine ⟨fun j m => coefficientRgSymmetricSourceKernel_comp (W j m),
    fun m => coefficientRgSymmetricSourceKernel_comp (Wuv m), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j e
    simp [coefficientRgSymmetricSourceKernel, hz j]
  · intro e
    simp [coefficientRgSymmetricSourceKernel, huv]
  · intro j m e
    exact norm_coefficientRgSymmetricSourceKernel_le _ _ fun σ => by
      simpa only [coefficientRgEdgeTupleDiameter_comp] using h.pointwise j m (e ∘ σ)
  · intro m e
    exact norm_coefficientRgSymmetricSourceKernel_le _ _ fun σ => by
      simpa only [coefficientRgEdgeTupleDiameter_comp] using h.uvPointwise m (e ∘ σ)
  · intro j e
    exact norm_coefficientRgSymmetricSourceKernel_le _ _ fun σ => by
      simpa only [coefficientRgEdgeTupleDiameter_comp] using h.merger j (e ∘ σ)
  · intro F A hA
    obtain ⟨hs, hu⟩ := h.expansions F A hA
    constructor
    · intro j
      change HasSum (fun m => coefficientRgSourceTaylorSum m
        (coefficientRgSymmetricSourceKernel (fun e : Fin m → F => W j m (fun i => (e i).1))) A) _
      simpa only [coefficientRgSourceTaylorSum_symmetrize] using hs j
    · change HasSum (fun m => coefficientRgSourceTaylorSum m
        (coefficientRgSymmetricSourceKernel (fun e : Fin m → F => Wuv m (fun i => (e i).1))) A) _
      simpa only [coefficientRgSourceTaylorSum_symmetrize] using hu

/-! ## Statement

The conditional helper uses the actual tied first step and the actual
source-only running terms. The general pointwise and resolved merger
estimates apply to every permutation by diameter invariance. The expansion
at zero forces degree zero to vanish. The Taylor identity applies on the
same finite source set and the same open disc.
-/

end TiltedIsing.Impl.RG
