-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteContinuous
import Mathlib.Tactic

/-! # Actual continuous multilinear canonical datum maps

Theorem 5.17 [`thm:conditional-renormalized-trees`].
The maps have the complete finite input carrier and the complete
irrelevant output carrier. No cutoff occurs in their definitions.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The literal homogeneous constant for arity r+1. -/
@[expose] noncomputable def jetKernelDatumConstant (r : ℕ) (c₁ cΓ : ℝ) : ℝ :=
  4 / ((r + 1 : ℕ) * (r : ℝ)) * (c₁ / cΓ) ^ r * ((2 : ℝ) ^ (r + 1))⁻¹

/-- Each actual normalized canonical datum, trimmed into the next chart,
is a continuous multilinear map, with continuity proved from the one-step and trimming bounds. -/
@[expose] noncomputable def JetKernelTreeShellControl.vertexContinuous
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    {r : ℕ} (hr : 1 ≤ r) (d : JetKernelOneStepColorDatum (r + 1))
    (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (cR : ℝ) (hcR : 0 ≤ cR)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) :=
  jetKernelTrimmedContinuous_of_pretrimBound Q hκ D k hd (S.vertexNormalized Q d ζ)
    (jetKernelDatumConstant r c₁ cΓ) cR (by
      unfold jetKernelDatumConstant
      have := S.line_pos
      have := S.gram_pos
      positivity) hcR
    (S.vertexNormalized_pretrim_le Q hr d ε ζ hε hζ hreserve) htrim

/-- Exact signed kernel identification for the continuous datum map. -/
theorem JetKernelTreeShellControl.vertexContinuous_kernel
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    {r : ℕ} (hr : 1 ≤ r) (d : JetKernelOneStepColorDatum (r + 1))
    (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (cR : ℝ) (hcR : 0 ≤ cR)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
    (v : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    (S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim v).val =
      (((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (v i).val)).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).trim D k := rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelDatumConstant`

```lean
@[expose] noncomputable def jetKernelDatumConstant (r: ℕ) (c₁ cΓ : ℝ): ℝ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexContinuous`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.vertexContinuous
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p}
 (Q: JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
 (hκ : 0 < Q.κ) (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 {r: ℕ} (hr: 1 ≤ r) (d: JetKernelOneStepColorDatum (r + 1))
 (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (cR: ℝ) (hcR: 0 ≤ cR)
 (htrim: ∀ K: JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
 ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s):
 ContinuousMultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexContinuous_kernel`

```lean
theorem JetKernelTreeShellControl.vertexContinuous_kernel
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p}
 (Q: JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
 (hκ : 0 < Q.κ) (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 {r: ℕ} (hr: 1 ≤ r) (d: JetKernelOneStepColorDatum (r + 1))
 (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (cR: ℝ) (hcR: 0 ≤ cR)
 (htrim: ∀ K: JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
 ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
 (v: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 (S.vertexContinuous Q hκ D k hd hr d ε ζ hε hζ hreserve cR hcR htrim v).val =
 (((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (v i).val)).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ).trim D k
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
