-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceFirstStep
public import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-!
# The first reference step, unconditionally

`normalizedPureReferenceBeta_zero_le_of_shellControl` proves `|B̂_0(t)| ≤ C₀ t²` for the project's
first step `j = 0` (eq. (5.17) [`eq:reference-constant-history`] at `j = 0`), given the primitive shell control of the
step-zero reference pairing. That control is supplied by the `criticalCausalShells_sourceRGShellBounds` (`RG/CoefficientRgShellControlAbsorbed`, the shell
hypotheses of Theorem 5.17 [`thm:conditional-renormalized-trees`], from the estimates of the
proof of Lemma 5.18 [`lem:infrared-covariance`]): at step `0` the causal shell is the
matching shell, whatever the scalar history, so the reference pairing at step `0` is literally
the pairing controlled there.

## `normalizedPureReferenceBeta_zero_le`

```lean
theorem normalizedPureReferenceBeta_zero_le (D : AdaptedInfraredCutoffData) :
    ∃ ε₁ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, |t| < ε₁ →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2
```

* Source: `eq:reference-constant-history` (eq. (5.17) [`eq:reference-constant-history`]) at `j = 0`, by the proof of
  `lem:reference-history-derivatives` (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]); no cancellation input.
* Premises: none (the datum `D` only). The former premise `hS` is discharged here.
* Quantifier order: `∀ D, ∃ ε₁ C₀, ∀ t`; `ε₁, C₀` depend only on `D`.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The step-zero reference pairing is the controlled matching-shell pairing. -/
theorem criticalCanonicalReferencePairing_zero_treeControl (D : AdaptedInfraredCutoffData) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      Nonempty (JetKernelTreeShellControl
        (criticalCanonicalReferencePairing D (fun _ => 0) 0) κ (infraredScale D.shell 0) c₁ cΓ) := by
  obtain ⟨ε₁, κ, c₁, cΓ, hε₁, hκ, hc₁, hcΓ, hshell⟩ := criticalCausalShells_sourceRGShellBounds D
  have h := hshell (fun _ => 0) (fun _ => 1) rfl rfl (fun k => by simp) true 0
    (fun k _ => by simpa using hε₁.le) 0 le_rfl
  exact ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, h.1.2⟩

/-- **The first reference step** (PROVEN, no premise): `|B̂_0(t)| ≤ C₀ t²` for small real `t`. -/
theorem normalizedPureReferenceBeta_zero_le (D : AdaptedInfraredCutoffData) :
    ∃ ε₁ > 0, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t : ℝ, |t| < ε₁ →
      |normalizedPureReferenceBeta D (fun _ => t) 0| ≤ C₀ * t ^ 2 := by
  obtain ⟨κ, c₁, cΓ, hκ, -, -, hS⟩ := criticalCanonicalReferencePairing_zero_treeControl D
  exact normalizedPureReferenceBeta_zero_le_of_shellControl D κ c₁ cΓ hκ hS

end TiltedIsing.Impl.RG
