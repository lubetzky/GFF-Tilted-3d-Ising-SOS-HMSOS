-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteTrimmed
public import TiltedIsing.Impl.RG.JetKernelTreeCompleteChart
import Mathlib.Tactic

/-! # Continuous trimmed datum maps on the full finite input space

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The generic lifting helper is used
only with the actual normalized canonical operator. Its output is a
kernel in the full next-scale irrelevant chart.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The adjacent scale, preserving the degree and spatial parameters. -/
@[expose] noncomputable def jetKernelHalfNormParameters (Q : JetKernelTreeNormParameters) :
    JetKernelTreeNormParameters where
  κ := Q.κ
  ρ := Q.ρ
  s := Q.s / 2
  rho_pos := Q.rho_pos
  scale_pos := half_pos Q.scale_pos

/-- A proved pretrim bound lifts a multilinear operator into the actual
irrelevant chart after sampling Taylor trimming. -/
@[expose] noncomputable def jetKernelTrimmedMultilinear_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A cR : ℝ)
    (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s) :
    MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) where
  toFun v := ⟨(M v).trim D k, (M v).trim_isIrrelevant D k,
    (htrim (M v)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hM v).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)))))⟩
  map_update_add' v i X Y := by
    apply Subtype.ext
    change (M (Function.update v i (X + Y))).trim D k =
      ((M (Function.update v i X)).trim D k).add ((M (Function.update v i Y)).trim D k)
    rw [M.map_update_add]
    apply JetKernel.trim_add_of_finiteAt
      (κ := Q.κ) (ρ := Q.ρ) (s := Q.s / 2) _ _ hκ Q.rho_pos (half_pos Q.scale_pos) D k hd
    all_goals
      exact JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le
        ((hM _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top))))
  map_update_smul' v i c X := by
    apply Subtype.ext
    change (M (Function.update v i (c • X))).trim D k =
      ((M (Function.update v i X)).trim D k).smul c
    rw [M.map_update_smul]
    exact JetKernel.trim_smul _ c D k

/-- The complete chart norm follows from the two actual kernel bounds. -/
theorem jetKernelTrimmedMultilinear_norm_le_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A cR : ℝ) (hA : 0 ≤ A) (hcR : 0 ≤ cR)
    (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
    (v : Fin r → JetKernelFiniteInputSpace p Q) :
    ‖jetKernelTrimmedMultilinear_of_pretrimBound Q hκ D k hd M A cR hM htrim v‖ ≤
      cR * A * ∏ i, ‖v i‖ := by
  have hb := (htrim (M v)).trans (mul_le_mul' le_rfl (hM v))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hcR, ← ENNReal.ofReal_prod_of_nonneg
    (fun _ _ => norm_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg hcR hA)] at hb
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The lifted map is continuous, with its proved numerical bound. -/
@[expose] noncomputable def jetKernelTrimmedContinuous_of_pretrimBound
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (M : MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
    (A cR : ℝ) (hA : 0 ≤ A) (hcR : 0 ≤ cR)
    (hM : ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
    (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s) :
    ContinuousMultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
      (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)) :=
  (jetKernelTrimmedMultilinear_of_pretrimBound Q hκ D k hd M A cR hM htrim).mkContinuous
    (cR * A) (jetKernelTrimmedMultilinear_norm_le_of_pretrimBound Q hκ D k hd M A cR
      hA hcR hM htrim)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelHalfNormParameters`

```lean
@[expose] noncomputable def jetKernelHalfNormParameters (Q: JetKernelTreeNormParameters):
 JetKernelTreeNormParameters
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelTrimmedMultilinear_of_pretrimBound`

```lean
@[expose] noncomputable def jetKernelTrimmedMultilinear_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters)
 (hκ : 0 < Q.κ) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A cR: ℝ)
 (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
 (htrim: ∀ K: JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
 ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s):
 MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelTrimmedMultilinear_norm_le_of_pretrimBound`

```lean
theorem jetKernelTrimmedMultilinear_norm_le_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters)
 (hκ : 0 < Q.κ) (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A cR: ℝ) (hA: 0 ≤ A) (hcR: 0 ≤ cR)
 (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
 (htrim: ∀ K: JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
 ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
 (v: Fin r → JetKernelFiniteInputSpace p Q):
 ‖jetKernelTrimmedMultilinear_of_pretrimBound Q hκ D k hd M A cR hM htrim v‖ ≤
 cR * A * ∏ i, ‖v i‖
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelTrimmedContinuous_of_pretrimBound`

```lean
@[expose] noncomputable def jetKernelTrimmedContinuous_of_pretrimBound
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (Q: JetKernelTreeNormParameters)
 (hκ : 0 < Q.κ) (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (M: MultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q) (JetKernel p))
 (A cR: ℝ) (hA: 0 ≤ A) (hcR: 0 ≤ cR)
 (hM: ∀ v, (M v).pretrimNorm Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal A * ∏ i, ENNReal.ofReal ‖v i‖)
 (htrim: ∀ K: JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
 ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s):
 ContinuousMultilinearMap ℂ (fun _ : Fin r => JetKernelFiniteInputSpace p Q)
 (JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
