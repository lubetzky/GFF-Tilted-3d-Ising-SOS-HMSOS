-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.RG.JetKernelTrimScalar
public import TiltedIsing.Impl.RG.JetKernelPretrimComparison
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Tactic

/-! # Continuous multilinear realizations of the trimmed canonical data

Theorem 5.17 [`thm:conditional-renormalized-trees`]. Each map below is the actual selected
contraction, with the branching factorial, normalization and trimming.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Field normalization is linear on the full signed kernel carrier. -/
@[expose] noncomputable def jetKernelNormalizeLinear
    (p : Fin 2 → ℝ × ℝ) (ζ : ℂ) : JetKernel p →ₗ[ℂ] JetKernel p where
  toFun K := K.normalize ζ
  map_add' K L := by
    apply JetKernel.ext_value
    funext n a x
    change _ * (_ + _) = _ * _ + _ * _
    ring
  map_smul' c K := by
    apply JetKernel.ext_value
    funext n a x
    change _ * (c * _) = c * (_ * _)
    ring

/-- Exact normalized, factorial-weighted datum before trimming. -/
@[expose] noncomputable def JetKernelTreeShellControl.vertexNormalized
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ) :
    MultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q) (JetKernel p) :=
  (jetKernelNormalizeLinear p ζ).compMultilinearMap
    (((Nat.factorial (r + 1) : ℂ)⁻¹) • S.vertexMultilinear Q.ρ Q.rho_pos d)

/-- The multilinear operator is the actual canonical coefficient. -/
theorem JetKernelTreeShellControl.vertexNormalized_apply
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ)
    (K : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    S.vertexNormalized Q d ζ K =
      ((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (K i).val)).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ := rfl

/-- Arity-one normalization has no branching factorial. -/
theorem JetKernelTreeShellControl.vertexNormalized_unary_apply
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (d : JetKernelOneStepColorDatum 1) (ζ : ℂ) (V : JetKernelFiniteInputSpace p Q) :
    S.vertexNormalized Q d ζ (fun _ => V) =
      (JetKernel.oneStepColorContraction g 1 d (fun _ => V.val)).normalize ζ := by
  rw [S.vertexNormalized_apply Q d ζ (fun _ => V)]
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one]

/-- The individual actual coefficient is bounded by the datum-summed estimate. -/
theorem JetKernelTreeShellControl.vertexNormalized_pretrim_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    {r : ℕ} (hr : 1 ≤ r) (d : JetKernelOneStepColorDatum (r + 1))
    (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (K : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    (S.vertexNormalized Q d ζ K).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal (4 / ((r + 1 : ℕ) * (r : ℝ)) * (c₁ / cΓ) ^ r *
        ((2 : ℝ) ^ (r + 1))⁻¹) * ∏ i, ENNReal.ofReal ‖K i‖ := by
  have hA := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).1
    (r + 1) (by omega) (fun i => (K i).val)
  have hd := (ENNReal.le_tsum (f := fun d : JetKernelOneStepColorDatum (r + 1) =>
    (((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (K i).val)).smul
      ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s) d).trans hA
  rw [S.vertexNormalized_apply Q d ζ K]
  simpa only [Nat.add_sub_cancel, jetKernelFiniteInputSpace_norm_eq] using hd

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelNormalizeLinear`

```lean
@[expose] noncomputable def jetKernelNormalizeLinear
 (p: Fin 2 → ℝ × ℝ) (ζ : ℂ): JetKernel p →ₗ[ℂ] JetKernel p
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexNormalized`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.vertexNormalized
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p}
 (Q: JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
 {r: ℕ} (d: JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ):
 MultilinearMap ℂ (fun _ : Fin (r + 1) => JetKernelFiniteInputSpace p Q) (JetKernel p)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexNormalized_apply`

```lean
theorem JetKernelTreeShellControl.vertexNormalized_apply
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p}
 (Q: JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
 {r: ℕ} (d: JetKernelOneStepColorDatum (r + 1)) (ζ : ℂ)
 (K: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 S.vertexNormalized Q d ζ K =
 ((JetKernel.oneStepColorContraction g (r + 1) d (fun i => (K i).val)).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexNormalized_unary_apply`

```lean
theorem JetKernelTreeShellControl.vertexNormalized_unary_apply
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p}
 (Q: JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
 (d: JetKernelOneStepColorDatum 1) (ζ : ℂ) (V: JetKernelFiniteInputSpace p Q):
 S.vertexNormalized Q d ζ (fun _ => V) =
 (JetKernel.oneStepColorContraction g 1 d (fun _ => V.val)).normalize ζ
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexNormalized_pretrim_le`

```lean
theorem JetKernelTreeShellControl.vertexNormalized_pretrim_le
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p}
 (Q: JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
 {r: ℕ} (hr: 1 ≤ r) (d: JetKernelOneStepColorDatum (r + 1))
 (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (K: Fin (r + 1) → JetKernelFiniteInputSpace p Q):
 (S.vertexNormalized Q d ζ K).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal (4 / ((r + 1 : ℕ) * (r: ℝ)) * (c₁ / cΓ) ^ r *
 ((2 : ℝ) ^ (r + 1))⁻¹) * ∏ i, ENNReal.ofReal ‖K i‖
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
