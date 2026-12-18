-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteNonlinear
public import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import Mathlib.Tactic

/-! # Identification of the concrete nonlinear map with canonical integration

Normal masses justify every interchange of the
canonical datum sums with normalization and sampled trimming.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- The concrete linear self map is the actual normalized and trimmed self part. -/
theorem JetKernelTreeShellControl.selfLinear_kernel
    (V : JetKernelFiniteInputSpace p Q) :
    (S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V).val =
      (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).trim D k := by
  let T := S.selfDatumContinuous Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
  let R := fun z : JetKernelOneStepCanonicalSelfIndex =>
    (JetKernel.oneStepCanonicalSelf g z V.val).normalize ζ
  have hn := S.selfDatumContinuous_sum_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
    (fun _ : Fin 1 => V)
  have hs := jetKernelDatum_summable_of_sum_norm_le T
    (cR * jetKernelSelfConstant cΓ Q.ρ)
    (S.selfDatumContinuous_sum_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim)
    (fun _ : Fin 1 => V)
  have hpre : (∑' z, (R z).pretrimNorm Q.κ Q.ρ Q.s) < ⊤ := by
    have hb := ((S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve).2 V.val
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top V.property)
  have hhalf := jetKernelTree_sum_normAt_half_lt_top_of_pretrim R Q.κ Q.ρ Q.s
    hκ.le Q.scale_pos.le hpre
  change (∑' z, T z (fun _ => V)).val = _
  rw [jetKernelChart_tsum_kernel (jetKernelHalfNormParameters Q) _ hs]
  have he (z : JetKernelOneStepCanonicalSelfIndex) :
      (T z (fun _ => V)).val = (R z).trim D k := by
    change (S.vertexNormalized Q z.datum ζ (fun _ => V)).trim D k = _
    rw [S.vertexNormalized_unary_apply Q z.datum ζ V]
    rfl
  simp_rw [he]
  rw [← JetKernel.trim_tsum_of_sum_normAt_lt_top R Q.κ Q.ρ (Q.s / 2)
    hκ Q.rho_pos (half_pos Q.scale_pos) hhalf D k hd]
  rw [show JetKernel.tsum R =
      ((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ from
    (JetKernel.normalize_tsum _ ζ).symm]

/-- The diagonal homogeneous series is normally convergent on the closed ball. -/
theorem JetKernelTreeShellControl.branching_norm_summable
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    Summable (fun n =>
      ‖S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n (fun _ => V)‖) := by
  let B := S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
  have hlam : 0 ≤ c₁ / cΓ := (div_pos S.line_pos S.gram_pos).le
  have hb (n : ℕ) : ‖B n (fun _ => V)‖ ≤
      cR * jetKernelOneStepMajorant n (c₁ / cΓ) ‖V‖ := by
    have ho := S.branchingCoefficients_norm_le Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n
    calc
      _ ≤ ‖B n‖ * ∏ _ : Fin (n + 2), ‖V‖ := (B n).le_opNorm _
      _ ≤ (cR * jetKernelOneStepMajorant n (c₁ / cΓ) 1) * ∏ _ : Fin (n + 2), ‖V‖ :=
        mul_le_mul_of_nonneg_right ho (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          jetKernelOneStepMajorant, one_pow, mul_one, mul_pow, pow_add]
        ring
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (cR * (c₁ / cΓ) * ‖V‖ ^ 2)
  apply hg.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  exact (hb n).trans ((mul_le_mul_of_nonneg_left
    (jetKernelOneStepMajorant_le n (c₁ / cΓ) ‖V‖ hlam (norm_nonneg _) hsmall).2 hcR).trans_eq (by ring))

/-- The concrete branching series is the actual normalized and trimmed branching part. -/
theorem JetKernelTreeShellControl.branching_kernel
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    (∑' n, S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n (fun _ => V)).val =
      (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ).trim D k := by
  let G := jetKernelCanonicalIntegration (fun _ => g)
  let R := fun (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) =>
    ((JetKernel.oneStepColorContraction g (n + 2) d (fun _ => V.val)).smul
      ((Nat.factorial (n + 2) : ℂ)⁻¹)).normalize ζ
  let W := fun n => JetKernel.tsum (R n)
  have hpre : (∑' n, ∑' d, (R n d).pretrimNorm Q.κ Q.ρ Q.s) < ⊤ := by
    have hb := G.branchingDatumSeries_bound_of_oneStepNormEstimate 0 Q.κ Q.ρ Q.s c₁ cΓ
      jetKernelOneStepSelfConstant ε ζ (S.oneStepEstimate Q.ρ ε ζ Q.rho_pos hε) hζ hreserve
      V.val ‖V‖ (norm_nonneg _) (le_of_eq (jetKernelFiniteInputSpace_norm_eq Q V))
      (div_pos S.line_pos S.gram_pos).le hsmall
    exact hb.trans_lt ENNReal.ofReal_lt_top
  have hwpre : (∑' n, (W n).pretrimNorm Q.κ Q.ρ Q.s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun n => JetKernel.tsum_pretrimNorm_le (R n) Q.κ Q.ρ Q.s)).trans_lt hpre
  have hwhalf := jetKernelTree_sum_normAt_half_lt_top_of_pretrim W Q.κ Q.ρ Q.s hκ.le Q.scale_pos.le hwpre
  have hinner (n : ℕ) : (W n).trim D k = JetKernel.tsum (fun d => (R n d).trim D k) := by
    have hp : (∑' d, (R n d).pretrimNorm Q.κ Q.ρ Q.s) < ⊤ := (ENNReal.le_tsum n).trans_lt hpre
    exact JetKernel.trim_tsum_of_sum_normAt_lt_top (R n) Q.κ Q.ρ (Q.s / 2) hκ Q.rho_pos
      (half_pos Q.scale_pos) (jetKernelTree_sum_normAt_half_lt_top_of_pretrim (R n)
        Q.κ Q.ρ Q.s hκ.le Q.scale_pos.le hp) D k hd
  have houter := JetKernel.trim_tsum_of_sum_normAt_lt_top W Q.κ Q.ρ (Q.s / 2) hκ Q.rho_pos
    (half_pos Q.scale_pos) hwhalf D k hd
  rw [jetKernelChart_tsum_kernel (jetKernelHalfNormParameters Q) _
    (S.branching_norm_summable Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V hsmall)]
  have he (n : ℕ) :
      (S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n (fun _ => V)).val =
      (W n).trim D k := by
    rw [hinner n]
    exact S.homogeneousContinuous_kernel Q hκ D k hd (r := n + 1) (by omega)
      ε ζ hε hζ hreserve cR hcR htrim (fun _ => V)
  simp_rw [he]
  rw [← houter]
  congr 1
  change JetKernel.tsum W = (G.branchingPart 0 V.val).normalize ζ
  rw [JetKernelIntegration.branchingPart, JetKernel.normalize_tsum]
  congr 1
  funext n
  exact (JetKernel.normalize_tsum _ ζ).symm

/-- The nonlinear chart map represents precisely the two contracted roles in the canonical recursion. -/
theorem JetKernelTreeShellControl.nonlinearMap_kernel
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V).val =
      ((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).trim D k).add
        ((((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ).trim D k) := by
  change _ + _ = _
  rw [S.selfLinear_kernel Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V,
    S.branching_kernel Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V hsmall]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernelTreeShellControl.selfLinear_kernel`

```lean
theorem JetKernelTreeShellControl.selfLinear_kernel
 (V: JetKernelFiniteInputSpace p Q):
 (S.selfLinear Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V).val =
 (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).trim D k
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.branching_norm_summable`

```lean
theorem JetKernelTreeShellControl.branching_norm_summable
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 Summable (fun n =>
 ‖S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n (fun _ => V)‖)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.branching_kernel`

```lean
theorem JetKernelTreeShellControl.branching_kernel
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 (∑' n, S.branchingCoefficients Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim n (fun _ => V)).val =
 (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ).trim D k
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.nonlinearMap_kernel`

```lean
theorem JetKernelTreeShellControl.nonlinearMap_kernel
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 (S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim V).val =
 ((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).trim D k).add
 ((((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ).trim D k)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
