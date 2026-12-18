-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalReference
public import TiltedIsing.Impl.RG.CriticalFlowPrescribedBetaStatements
import Mathlib.Tactic

/-! # The prescribed-history beta after causal reference normalization -/

public section
open scoped ENNReal ComplexConjugate
namespace TiltedIsing.Impl.RG

/-- The normalization and field ratio used in the full flow are evaluated
on the pure reference interaction with the same quartic history. -/
@[expose] noncomputable def sourceCriticalNormalization
    (D : AdaptedInfraredCutoffData) (initialReference : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) :
    ReferenceNormalizationRecursion (criticalPhysicalNormalizationJet D initialReference quartics) :=
  criticalCausalNormalization _

/-- The two-history forcing of §5.4.2 [`sec:critical-flow`] in the fields of the source.
The reference kinetic jet is +z L before absorption.
The remaining slope correction in outgoing field units is −z L/(1+z). -/
@[expose] noncomputable def sourceCausalCriticalBeta
    (D : AdaptedInfraredCutoffData) (initialFull initialReference : Fin 2 → (ℝ × ℝ) → ℂ)
    (V₀ : JetKernel D.shell.p) (H : SourceCriticalHistory) (j : ℕ) : JetLocalCoefficients :=
  let R := sourceCriticalNormalization D initialReference H.lambda
  let ζ := fun k => 1 + (R.z (k + 1) : ℂ)
  let g := criticalCausalShells D initialFull R.z R.Z false
  let B := sourceRGCriticalBeta D g (sourceCriticalPrescribedHistory H ζ) V₀ j
  { B with slope := fun w a =>
      B.slope w a - (R.z (j + 1) : ℂ) * linearDispersion D.shell w (jetMomentumBasis a) / ζ j }

/-- The real-history locus of §5.4.2 [`sec:critical-flow`], with the quartic already real. -/
@[expose] def SourceCriticalHistoryReal (H : SourceCriticalHistory) : Prop :=
  (∀ j w, (H.q j).1 (criticalFermiExchange w) = conj ((H.q j).1 w)) ∧
  ∀ j w a, (H.q j).2 (criticalFermiExchange w, a) = -conj ((H.q j).2 (w, a))

/-- The two bounds of §5.4.2 [`sec:critical-flow`] evaluated on the actual causal
prescribed-history beta, with the same initial endpoint for both histories. -/
@[expose] noncomputable def SourceCausalCriticalLiteralTwoHistory
    (D : AdaptedInfraredCutoffData) (initialFull initialReference : Fin 2 → (ℝ × ℝ) → ℂ)
    (V₀ : JetKernel D.shell.p) (ε ρ δ C : ℝ) : Prop :=
  let F := fun H j => jetFlowLocalEncode (sourceCausalCriticalBeta D initialFull initialReference V₀ H j)
  (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + infraredScale D.shell 0) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
    SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j - F H' j‖)) ≤
      ENNReal.ofReal (C * (ε + infraredScale D.shell 0 + δ / ε)) *
        sourceCriticalHistoryDistance H H'

/-- The beta in Lemma 5.22 [`lem:reference-history-derivatives`] evaluated with the concrete
pure reference scalar and quartic readouts. -/
@[expose] noncomputable def sourceCausalReferenceBeta
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) (j : ℕ) :
    ℝ :=
  let R := sourceCriticalNormalization D initial quartics
  (criticalReferenceOutputAction D initial quartics R.z j).localPart.quartic.re /
    (1 + R.z (j + 1)) ^ 2 - quartics j

/-- Identifying the finite-prefix readout with the full causal pure
reference action gives precisely the manuscript's normalized formula. -/
theorem sourceCausalReferenceBeta_eq_normalizedReferenceBeta
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) (j : ℕ)
    (hden : let J := criticalPhysicalNormalizationJet D initial quartics
      let R := sourceCriticalNormalization D initial quartics
      1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0) :
    let J := criticalPhysicalNormalizationJet D initial quartics
    let R := sourceCriticalNormalization D initial quartics
    sourceCausalReferenceBeta D initial quartics j =
      normalizedReferenceBeta J R (criticalReferenceQuarticJet D initial) j hden := by
  let J := criticalPhysicalNormalizationJet D initial quartics
  let R := sourceCriticalNormalization D initial quartics
  change sourceCausalReferenceBeta D initial quartics j =
    normalizedReferenceBeta J R (criticalReferenceQuarticJet D initial) j hden
  have hex (x : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => x i.1) k = x k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  have hp := criticalReferenceUnrescaled_congr_prefix D initial j
    (hex quartics) (hex R.z)
  have hn := (normalizedReferenceBeta_sourceFormula J R.z
    (criticalReferenceQuarticJet D initial) j R hden hden).2
  rw [hn, ← (R.step j).1]
  change _ =
    (quartics j + criticalReferenceQuarticJet D initial j (fun i => quartics i.1) (fun i => R.z i.1)) /
      (1 + R.z (j + 1)) ^ 2 - quartics j
  unfold criticalReferenceQuarticJet criticalReferenceOutputAction
  rw [hp]
  simp only [Fin.val_last]
  change (criticalReferenceOutputAction D initial quartics R.z j).localPart.quartic.re /
      (1 + R.z (j + 1)) ^ 2 - quartics j =
    (quartics j + ((criticalReferenceOutputAction D initial quartics R.z j).localPart.quartic.re -
      quartics j)) / (1 + R.z (j + 1)) ^ 2 - quartics j
  ring

/-- The source cancellation with concrete normalization, eq. (5.17) [`eq:reference-constant-history`]. -/
@[expose] noncomputable def SourceCausalReferenceConstantHistory
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
    |sourceCausalReferenceBeta D initial (fun _ => t) j| ≤
      C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)

end TiltedIsing.Impl.RG

/-!
## Statements

### `SourceCausalCriticalLiteralTwoHistory`

```lean
@[expose] noncomputable def SourceCausalCriticalLiteralTwoHistory
    (D : AdaptedInfraredCutoffData) (initialFull initialReference : Fin 2 → (ℝ × ℝ) → ℂ)
    (V₀ : JetKernel D.shell.p) (ε ρ δ C : ℝ) : Prop :=
  let F := fun H j => jetFlowLocalEncode (sourceCausalCriticalBeta D initialFull initialReference V₀ H j)
  (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + infraredScale D.shell 0) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
    SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖F H j - F H' j‖)) ≤
      ENNReal.ofReal (C * (ε + infraredScale D.shell 0 + δ / ε)) *
        sourceCriticalHistoryDistance H H'
```

§5.4.2 [`sec:critical-flow`]. The two conjuncts are the size and Lipschitz bounds on the real locus. The same initial kernel supplies the common remainder. C is a parameter for this fixed-cutoff instance.

### `sourceCausalReferenceBeta_eq_normalizedReferenceBeta`

```lean
theorem sourceCausalReferenceBeta_eq_normalizedReferenceBeta
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ)
    (quartics : CriticalQuarticHistory) (j : ℕ)
    (hden : let J := criticalPhysicalNormalizationJet D initial quartics
      let R := sourceCriticalNormalization D initial quartics
      1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0) :
    let J := criticalPhysicalNormalizationJet D initial quartics
    let R := sourceCriticalNormalization D initial quartics
    sourceCausalReferenceBeta D initial quartics j =
      normalizedReferenceBeta J R (criticalReferenceQuarticJet D initial) j hden
```

§5.4.1 [`sec:infrared-scales`]. The denominator is nonzero. Both readouts use the same pure interaction and the same causal history. The identity precedes any comparison with the cited continuum model.

### `SourceCausalReferenceConstantHistory`

```lean
@[expose] noncomputable def SourceCausalReferenceConstantHistory
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ) : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
    |sourceCausalReferenceBeta D initial (fun _ => t) j| ≤
      C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j)
```

Eq. (5.17) [`eq:reference-constant-history`]. The real quartic is constant and the recurrence is the pure reference recurrence. C is uniform in the scale and t.

-/
