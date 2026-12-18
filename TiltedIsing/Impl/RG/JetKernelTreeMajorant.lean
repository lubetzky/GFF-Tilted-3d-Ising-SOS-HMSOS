-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowStatements
public import TiltedIsing.Impl.RG.JetKernelFlowScalarBound
import Mathlib.Tactic

/-!
# The scalar equality recursion for the tree majorant

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The recursion
here is positive, before signed kernels are summed. Its uniform bound
uses the exact constant choices, without taking a step inequality as a
hypothesis. Identifying the physical tree mass with a subsolution is a
separate combinatorial obligation.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Carry contraction. -/
@[expose] noncomputable def jetFlowCarryDecay : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))

/-- Equality in the scalar recurrence used in the proof of the flow bounds.
The linear self term acts only on the irrelevant child mass. -/
@[expose] noncomputable def jetKernelTreeScalarMajorant
    (C : JetFlowConstants) (ε δ : ℝ) : ℕ → ℝ
  | 0 => 3 * C.cS * δ
  | h + 1 =>
    (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
      (Real.sqrt C.cΓ / C.ρ) ^ 2 +
      4 * C.cR * (C.c₁ / C.cΓ) * jetKernelTreeScalarMajorant C ε δ h) *
        jetKernelTreeScalarMajorant C ε δ h +
          4 * C.cR * (C.c₁ / C.cΓ) * (C.CLoc * ε) ^ 2

/-- C is chosen in a fixed order, 0≤δ≤ε≤ε₀.
The equality scalar solution is finite at every h and has precisely
the flow-bound initial decay and quadratic forcing constant. No flow or
tree expansion identity is a premise or a conclusion of this lemma. -/
theorem jetKernelTreeScalarMajorant_bound
    (C : JetFlowConstants) (ε δ : ℝ)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀) (h : ℕ) :
    jetKernelTreeScalarMajorant C ε δ h ≤
      jetFlowDecay ^ h * (3 * C.cS * δ) + C.C₁ * (C.CLoc * ε) ^ 2 := by
  have hCS : 0 ≤ C.cS := C.cS_pos.le
  have hCR : 0 < C.cR := by
    dsimp [JetFlowConstants.cR]
    exact mul_pos (mul_pos (by norm_num) C.cS_pos)
      (lt_max_of_lt_left C.mom₁_pos)
  have hCLoc : 0 ≤ C.CLoc := by dsimp [JetFlowConstants.CLoc]; positivity
  have hlam : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hb : 0 ≤ 4 * C.cR * (C.c₁ / C.cΓ) := by positivity
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := div_nonneg hb (by linarith)
  have he : 0 ≤ ε := hδ.trans hδε
  have hB : C.C₁ * (C.CLoc * ε) ^ 2 =
      (4 * C.cR * (C.c₁ / C.cΓ)) * (C.CLoc * ε) ^ 2 / (1 - jetFlowDecay) := by
    unfold JetFlowConstants.C₁
    ring
  have hforce : 0 ≤ 4 * C.cR * (C.c₁ / C.cΓ) * (C.CLoc * ε) ^ 2 := by positivity
  have hself : 0 ≤ 4 * C.cR * jetKernelOneStepSelfConstant *
      (Real.sqrt C.cΓ / C.ρ) ^ 2 := by
    have hs : 0 ≤ jetKernelOneStepSelfConstant := by
      have hh := jetKernelOneStep_le_self_constant 0
      norm_num at hh
      linarith
    positivity
  have hu : ∀ h, 0 ≤ jetKernelTreeScalarMajorant C ε δ h := by
    intro h
    induction h with
    | zero => dsimp [jetKernelTreeScalarMajorant]; positivity
    | succ h ih =>
      change 0 ≤ (jetFlowCarryDecay + _ + _ * jetKernelTreeScalarMajorant C ε δ h) *
        jetKernelTreeScalarMajorant C ε δ h + _
      have hcarry : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
      positivity
  have hmass : 3 * C.cS * δ + C.C₁ * (C.CLoc * ε) ^ 2 ≤
      (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀ := by
    have hd : δ ≤ C.ε₀ := hδε.trans hε
    have hep : ε ^ 2 ≤ C.ε₀ ^ 2 := pow_le_pow_left₀ he hε 2
    have hfirst := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3 * C.cS)
    have hsecond := mul_le_mul_of_nonneg_left hep
      (mul_nonneg hC₁ (sq_nonneg C.CLoc))
    nlinarith [mul_nonneg hCLoc C.epsilon_pos.le]
  have hsmall : jetFlowCarryDecay +
      4 * C.cR * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 +
      (4 * C.cR * (C.c₁ / C.cΓ)) *
        (3 * C.cS * δ + (4 * C.cR * (C.c₁ / C.cΓ)) *
          (C.CLoc * ε) ^ 2 / (1 - jetFlowDecay)) ≤ jetFlowDecay := by
    rw [← hB]
    have hm := mul_le_mul_of_nonneg_left hmass hb
    have hs := C.self_reserve
    have hn := C.nonlinear_reserve
    change 4 * C.cR * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 ≤
      (jetFlowDecay - jetFlowCarryDecay) / 2 at hs
    change 8 * C.cR * (C.c₁ / C.cΓ) *
      (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀ ≤
      (jetFlowDecay - jetFlowCarryDecay) / 2 at hn
    have hgap : jetFlowCarryDecay ≤ jetFlowDecay := by
      exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : -(15 / 16 : ℝ) < -(7 / 8 : ℝ))).le
    nlinarith
  have ht := jetFlowScalar_bound_of_step (jetKernelTreeScalarMajorant C ε δ)
    jetFlowCarryDecay
    (4 * C.cR * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2)
    (4 * C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) jetFlowDecay
    hu hb (by positivity) hq hq1 hsmall (by rfl)
    (fun _ => le_refl _) h
  rwa [← hB] at ht

end TiltedIsing.Impl.RG

/-!
## Statements

### `jetKernelTreeScalarMajorant_bound`

```lean
theorem jetKernelTreeScalarMajorant_bound
    (C : JetFlowConstants) (ε δ : ℝ)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀) (h : ℕ) :
    jetKernelTreeScalarMajorant C ε δ h ≤
      jetFlowDecay ^ h * (3 * C.cS * δ) + C.C₁ * (C.CLoc * ε) ^ 2
```

Quantifiers: the displayed binders, in order.
Conclusion: the displayed proposition (or definition body).
Source clauses and scope: the declaration docstring immediately above.
This statement does not claim a source node has been proved.

-/
