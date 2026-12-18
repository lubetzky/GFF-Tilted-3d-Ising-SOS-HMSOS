-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
public import TiltedIsing.Impl.RG.CriticalFlowHistoryNorms
public import TiltedIsing.Impl.RG.JetKernelFlowStatements

/-! # Critical beta estimates in prescribed physical normalization

Eq. (5.17) [`eq:reference-constant-history`]. The inequalities here use the
physical source beta readout of the Wick integration and localization.
They are statements at a prescribed normalization.
-/

public section
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Quadratic histories retain two constant jets and two momentum
directions for each of the two Fermi flavors. -/
abbrev SourceCriticalHistory := CriticalFlowHistory (Fin 2) (Fin 2 × Fin 2)

/-- Use the given physical history in each input action, with the
normalization ratio determined separately by the reference computation. -/
@[expose] def sourceCriticalPrescribedHistory
    (H : SourceCriticalHistory) (ζ : ℕ → ℂ) : JetKernelPrescribedHistory :=
  ⟨fun j => ⟨(H.q j).1, fun w a => (H.q j).2 (w, a), H.lambda j⟩, ζ⟩

/-- The source distance between two histories with the same initial
quartic, expressed as an extended supremum to keep its definition total. -/
@[expose] noncomputable def sourceCriticalHistoryDistance
    (H H' : SourceCriticalHistory) : ENNReal :=
  ⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j *
    max ‖H.q j - H'.q j‖
      |(H.lambda (j + 1) - H.lambda j) - (H'.lambda (j + 1) - H'.lambda j)|)

/-- The three small-history bounds in §5.4.2 [`sec:critical-flow`]. The quartic supremum
bound is written pointwise so its meaning needs no boundedness premise. -/
@[expose] noncomputable def SourceCriticalHistorySmall
    (H : SourceCriticalHistory) (ε ρ : ℝ) : Prop :=
  (∀ j, |H.lambda j| ≤ ε) ∧ criticalFlowQuadraticHistoryNorm H ≤ ENNReal.ofReal ρ ∧
    criticalFlowQuarticIncrementNorm H ≤ ρ ∧ ρ ≤ ε

/-- Size and two-history difference inequalities on the computed full
betas of a common initial endpoint, at the supplied normalization rule
and shells. A uniformity theorem must choose C before the small s₀. -/
@[expose] noncomputable def SourceCriticalLiteralTwoHistoryAtPrescribedNormalization
    (D : AdaptedInfraredCutoffData) (V₀ : JetKernel D.shell.p)
    (ζ : CriticalQuarticHistory → ℕ → ℂ)
    (shells : CriticalQuarticHistory → SourceRGNormalizedShells)
    (ε ρ δ C : ℝ) : Prop :=
  let F := fun (H : SourceCriticalHistory) j => jetFlowLocalEncode
    (sourceRGCriticalBeta D (shells H.lambda) (sourceCriticalPrescribedHistory H (ζ H.lambda)) V₀ j)
  (∀ H, SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + infraredScale D.shell 0) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j - F H' j‖)) ≤
      ENNReal.ofReal (C * (ε + infraredScale D.shell 0 + δ / ε)) *
        sourceCriticalHistoryDistance H H'

/-- The real constant-history inequality in eq. (5.17) [`eq:reference-constant-history`] for the pure
quartic source class. The normalization rule and normalized reference
shells must be those associated with this same constant history. -/
@[expose] noncomputable def SourceReferenceConstantHistoryAtPrescribedNormalization
    (D : AdaptedInfraredCutoffData)
    (ζ : ℝ → ℕ → ℂ) (shells : ℝ → SourceRGNormalizedShells) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
    let H : JetKernelPrescribedHistory := ⟨fun _ => ⟨0, 0, t⟩, ζ t⟩
    ‖(sourceRGCriticalBeta D (shells t) H (JetKernel.zero D.shell.p) j).quartic‖ ≤
      C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)

end TiltedIsing.Impl.RG

/-!
## Statements

### `SourceCriticalLiteralTwoHistoryAtPrescribedNormalization`

```lean
@[expose] noncomputable def SourceCriticalLiteralTwoHistoryAtPrescribedNormalization
    (D : AdaptedInfraredCutoffData) (V₀ : JetKernel D.shell.p)
    (ζ : CriticalQuarticHistory → ℕ → ℂ)
    (shells : CriticalQuarticHistory → SourceRGNormalizedShells)
    (ε ρ δ C : ℝ) : Prop :=
  let F := fun (H : SourceCriticalHistory) j => jetFlowLocalEncode
    (sourceRGCriticalBeta D (shells H.lambda) (sourceCriticalPrescribedHistory H (ζ H.lambda)) V₀ j)
  (∀ H, SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + infraredScale D.shell 0) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j - F H' j‖)) ≤
      ENNReal.ofReal (C * (ε + infraredScale D.shell 0 + δ / ε)) *
        sourceCriticalHistoryDistance H H'
```

* The full beta includes the normalization drift and both quadratic Fermi labels.
* The same V₀ defines a common R₀ and the equality of initial quartics supplies the other matching hypothesis.
* The iSup expressions are the stated weighted force bounds, and the Lipschitz constant contains δ/ε.
* The uniform choice of C and the causal reference normalization are independent obligations.

### `SourceReferenceConstantHistoryAtPrescribedNormalization`

```lean
@[expose] noncomputable def SourceReferenceConstantHistoryAtPrescribedNormalization
    (D : AdaptedInfraredCutoffData)
    (ζ : ℝ → ℕ → ℂ) (shells : ℝ → SourceRGNormalizedShells) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
    let H : JetKernelPrescribedHistory := ⟨fun _ => ⟨0, 0, t⟩, ζ t⟩
    ‖(sourceRGCriticalBeta D (shells t) H (JetKernel.zero D.shell.p) j).quartic‖ ≤
      C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)
```

* The quartic is the same real t on every scale, the quadratic history is zero, and there is no initial irrelevant interaction.
* The bound is uniform in j with exponent 1/2 and quadratic prefactor in t.
* The supplied shell and ratio functions must be identified with the causal pure linear reference evolution.

-/
