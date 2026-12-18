-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceBetaMemory
public import TiltedIsing.Impl.RG.JetKernelTreeFullChart
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl

/-! # Propagator pencils and source short memory, Theorem 5.17 [`thm:conditional-renormalized-trees`]

The complex derivative inserts one marked propagator in the signed
Gaussian contractions at the selected scale. At a tree level different
occurrences can contribute to the same derivative.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The source pairing of all jets of a single Fourier multiplier. -/
@[expose] noncomputable def sourceRGShellPairing
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ) :
    JetKernelOneStepPairingData D.shell.p :=
  jetKernelOneStepShellPairingData D.shell.p
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (g w)))

/-- The shell variation acts only at the selected integration step. -/
@[expose] noncomputable def sourceRGShellPencil
    (shells : SourceRGNormalizedShells) (k : ℕ)
    (dg : Fin 2 → (ℝ × ℝ) → ℂ) (θ : ℂ) : SourceRGNormalizedShells :=
  fun j w q => shells j w q + if j = k then θ * dg w q else 0

/-- The support and integrated line and Gram bounds, before specifying a
pointwise smooth representative of the multiplier. -/
@[expose] noncomputable def SourceRGShellIntegratedBounds
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) : Prop :=
  (∀ w, Function.support (g w) ⊆ adaptedInfraredMomentumAnnulus D k) ∧
    Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D g) κ
      (infraredScale D.shell k) c₁ cΓ)

/-- Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.18 [`lem:infrared-covariance`]. The source shell is the
specified smooth normalized multiplier, so its grid values are determined
by its continuum Fourier interpolation. -/
@[expose] noncomputable def SourceRGShellBounds
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) : Prop :=
  SourceRGShellIntegratedBounds D k κ c₁ cΓ g ∧
    ∀ w (n : ℕ), ContDiff ℝ n (g w)

/-- A single relative-size d perturbation produces a beta derivative
with the source memory factor. The derivative is of the localized
physical interaction with the same history and initial endpoint. -/
@[expose] noncomputable def ConditionalRenormalizedTreesPropagatorBetaMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ ρ C d : ℝ) (k j : ℕ) (dg : Fin 2 → (ℝ × ℝ) → ℂ) : Prop :=
  let size := fun (K : JetKernel D.shell.p) =>
    SourceRGAction.rootSize (D := D) (j := k) κ ρ
      (Quotient.mk (sourceRGActionSetoid D k) K)
  let activity := ∑' t, size (sourceRGTreeInput D shells H V₀ k t)
  let B := fun θ => jetFlowLocalEncode
    (sourceRGSampledGeneratedBeta D (sourceRGShellPencil shells k dg θ) H V₀ j)
  AnalyticAt ℂ B 0 ∧
    ENNReal.ofReal ‖deriv B 0‖ ≤
      ENNReal.ofReal (C * d * (2 : ℝ) ^ (-shortMemoryExponent * (j - k))) * activity

/-- The corresponding derivative of the source interaction, measured
in dimensionless output root units. The derivative is represented by
the derivative of a locally analytic family realizing the physical classes. -/
@[expose] noncomputable def ConditionalRenormalizedTreesPropagatorRootMemoryStatement
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
    (κ : ℝ) (ρ : {x : ℝ // 0 < x}) (C d : ℝ) (k j : ℕ)
    (dg : Fin 2 → (ℝ × ℝ) → ℂ) : Prop :=
  let s := infraredScale D.shell (j + 1)
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ.val, s, ρ.property,
    div_pos D.shell.dStar.property (by positivity)⟩
  let activity := ∑' t, SourceRGAction.rootSize (D := D) (j := k) κ ρ.val
    (Quotient.mk (sourceRGActionSetoid D k) (sourceRGTreeInput D shells H V₀ k t))
  ∃ F : ℂ → JetKernelTreeFullSpace D.shell.p Q,
    AnalyticAt ℂ F 0 ∧
    (∀ᶠ θ in nhds (0 : ℂ),
      Quotient.mk (sourceRGActionSetoid D (j + 1)) (F θ).val =
        coefficientRgSampledIntegratedAction D (sourceRGShellPencil shells k dg θ) H V₀ (j + 1)) ∧
    SourceRGAction.rootSize (D := D) (j := j + 1) κ ρ.val
      (Quotient.mk (sourceRGActionSetoid D (j + 1)) (deriv F 0).val) ≤
      ENNReal.ofReal (C * d * (2 : ℝ) ^ (-shortMemoryExponent * (j - k))) * activity

end TiltedIsing.Impl.RG

/-!
## Statements

### `SourceRGShellBounds`

```lean
@[expose] noncomputable def SourceRGShellBounds
 (D: AdaptedInfraredCutoffData) (k: ℕ) (κ c₁ cΓ : ℝ)
 (g: Fin 2 → (ℝ × ℝ) → ℂ): Prop :=
 SourceRGShellIntegratedBounds D k κ c₁ cΓ g ∧
 ∀ w (n: ℕ), ContDiff ℝ n (g w)
```

Theorem 5.17 [`thm:conditional-renormalized-trees`] invokes the normalized propagators with uniform shell
and differentiated Gram bounds. `SourceRGShellIntegratedBounds` is
the annulus support and integrated estimate at the existing scales
and constants. The proof of Lemma 5.18 [`lem:infrared-covariance`] and specify smooth shell multipliers
on both flavors, expressed here at every finite derivative order.

### `ConditionalRenormalizedTreesPropagatorBetaMemoryStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesPropagatorBetaMemoryStatement
 (D: AdaptedInfraredCutoffData) (shells: SourceRGNormalizedShells)
 (H: JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
 (κ ρ C d: ℝ) (k j: ℕ) (dg: Fin 2 → (ℝ × ℝ) → ℂ): Prop :=
 let size := fun (K: JetKernel D.shell.p) =>
 SourceRGAction.rootSize (D := D) (j := k) κ ρ
 (Quotient.mk (sourceRGActionSetoid D k) K)
 let activity := ∑' t, size (sourceRGTreeInput D shells H V₀ k t)
 let B := fun θ => jetFlowLocalEncode
 (sourceRGSampledGeneratedBeta D (sourceRGShellPencil shells k dg θ) H V₀ j)
 AnalyticAt ℂ B 0 ∧
 ENNReal.ofReal ‖deriv B 0‖ ≤
 ENNReal.ofReal (C * d * (2 : ℝ) ^ (-shortMemoryExponent * (j - k))) * activity
```

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The complex pencil varies only the shell at k with relative size d. Its single derivative inserts one propagator in the signed contractions and the beta norm has the requested decay.

### `ConditionalRenormalizedTreesPropagatorRootMemoryStatement`

```lean
@[expose] noncomputable def ConditionalRenormalizedTreesPropagatorRootMemoryStatement
 (D: AdaptedInfraredCutoffData) (shells: SourceRGNormalizedShells)
 (H: JetKernelPrescribedHistory) (V₀ : JetKernel D.shell.p)
 (κ : ℝ) (ρ : {x: ℝ // 0 < x}) (C d: ℝ) (k j: ℕ)
 (dg: Fin 2 → (ℝ × ℝ) → ℂ): Prop :=
 let s := infraredScale D.shell (j + 1)
 let Q: JetKernelTreeNormParameters := ⟨κ, ρ.val, s, ρ.property,
 div_pos D.shell.dStar.property (by positivity)⟩
 let activity := ∑' t, SourceRGAction.rootSize (D := D) (j := k) κ ρ.val
 (Quotient.mk (sourceRGActionSetoid D k) (sourceRGTreeInput D shells H V₀ k t))
 ∃ F: ℂ → JetKernelTreeFullSpace D.shell.p Q,
 AnalyticAt ℂ F 0 ∧
 (∀ᶠ θ in nhds (0 : ℂ),
 Quotient.mk (sourceRGActionSetoid D (j + 1)) (F θ).val =
 coefficientRgSampledIntegratedAction D (sourceRGShellPencil shells k dg θ) H V₀ (j + 1)) ∧
 SourceRGAction.rootSize (D := D) (j := j + 1) κ ρ.val
 (Quotient.mk (sourceRGActionSetoid D (j + 1)) (deriv F 0).val) ≤
 ENNReal.ofReal (C * d * (2 : ℝ) ^ (-shortMemoryExponent * (j - k))) * activity
```

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The output is measured on momentum classes and the differentiable representative uses the dimensionless output norm. The marked shell and positive input activity are at k.

-/
