-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepSeries
public import TiltedIsing.Impl.RG.JetKernelOneStepAbstractDifferential
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Analyticity from the homogeneous coefficients

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The formal series is
made of actual continuous multilinear maps; its first two coefficients
vanish for the branching part. The radius estimate is derived from the
specific homogeneous bound. Construction of those maps from
the canonical selected contractions is a separate obligation.
-/

public section
open Classical
open scoped NNReal ENNReal
namespace TiltedIsing.Impl.RG

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The complete formal branching series, with its absent constant and
linear terms recorded as zero and every higher arity unchanged. -/
@[expose] noncomputable def jetKernelBranchingFormalSeries
    (B : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F) :
    FormalMultilinearSeries ℂ E F
  | 0 => 0
  | 1 => 0
  | k + 2 => B k

/-- Adding the two absent arities preserves the actual infinite sum,
including its convergence behavior. -/
theorem jetKernelBranchingFormalSeries_sum
    (B : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
    (x : E) :
    (jetKernelBranchingFormalSeries B).sum x = ∑' k, B k (fun _ => x) := by
  let f := fun n => jetKernelBranchingFormalSeries B n (fun _ => x)
  change (∑' n, f n) = _
  by_cases hs : Summable f
  · have hh := hs.sum_add_tsum_nat_add 2
    simpa [f, jetKernelBranchingFormalSeries, Finset.sum_range_succ] using hh.symm
  · have hn : ¬ Summable (fun k => B k (fun _ => x)) := by
      intro hh
      apply hs
      apply (summable_nat_add_iff 2).mp
      simpa only [f, jetKernelBranchingFormalSeries] using hh
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hn]

/-- The homogeneous bound gives radius at least `lambda⁻¹`
on an arbitrary Banach kernel carrier. This estimate includes all degrees;
there is no finite-degree analyticity surrogate. -/
theorem jetKernelNonlinear_radius_ge_of_operatorBounds
    (P : FormalMultilinearSeries ℂ E F) (lam : ℝ) (hlam : 0 < lam)
    (hzero : P 0 = 0) (hone : P 1 = 0)
    (hP : ∀ k, ‖P (k + 2)‖ ≤ jetKernelOneStepMajorant k lam 1) :
    ENNReal.ofReal lam⁻¹ ≤ P.radius := by
  let r : ℝ≥0 := ⟨lam⁻¹, (inv_pos.mpr hlam).le⟩
  have hr : lam * (r : ℝ) = 1 := by
    exact mul_inv_cancel₀ hlam.ne'
  have hb : (r : ENNReal) ≤ P.radius := by
    apply P.le_radius_of_bound (lam * (r : ℝ) ^ 2)
    intro n
    rcases n with _ | _ | k
    · simp only [hzero, norm_zero, zero_mul]
      positivity
    · simp only [hone, norm_zero, zero_mul]
      positivity
    · calc
        ‖P (k + 2)‖ * (r : ℝ) ^ (k + 2) ≤
            jetKernelOneStepMajorant k lam 1 * (r : ℝ) ^ (k + 2) :=
          mul_le_mul_of_nonneg_right (hP k) (pow_nonneg r.property _)
        _ = jetKernelOneStepMajorant k lam (r : ℝ) := by
          simp only [jetKernelOneStepMajorant, one_pow, mul_one, mul_pow, pow_add]
          ring
        _ ≤ lam * (r : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k :=
          (jetKernelOneStepMajorant_le k lam r hlam.le r.property hr.le).2
        _ ≤ lam * (r : ℝ) ^ 2 :=
          mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (by norm_num) (by norm_num))
  rw [ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr hlam).le]
  exact hb

/-- The genuine multilinear series is analytic throughout the open
small-activity ball, with the bound independent of any truncation. -/
theorem jetKernelNonlinear_analyticOnNhd_of_operatorBounds [CompleteSpace F]
    (P : FormalMultilinearSeries ℂ E F) (lam : ℝ) (hlam : 0 < lam)
    (hzero : P 0 = 0) (hone : P 1 = 0)
    (hP : ∀ k, ‖P (k + 2)‖ ≤ jetKernelOneStepMajorant k lam 1) :
    AnalyticOnNhd ℂ P.sum (Metric.eball (0 : E) (ENNReal.ofReal lam⁻¹)) := by
  apply P.analyticOnNhd.mono
  exact Metric.eball_subset_eball
    (jetKernelNonlinear_radius_ge_of_operatorBounds P lam hlam hzero hone hP)

/-- The arity-indexed homogeneous sum itself is analytic on the full
open ball. This is the same function whose marked derivative
is estimated in `jetKernelOneStep_hasFDerivAt_series_of_operatorBounds`. -/
theorem jetKernelBranching_analyticOnNhd_of_operatorBounds [CompleteSpace F]
    (B : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
    (lam : ℝ) (hlam : 0 < lam)
    (hB : ∀ k, ‖B k‖ ≤ jetKernelOneStepMajorant k lam 1) :
    AnalyticOnNhd ℂ (fun x => ∑' k, B k (fun _ => x))
      (Metric.eball (0 : E) (ENNReal.ofReal lam⁻¹)) := by
  have he : (jetKernelBranchingFormalSeries B).sum =
      (fun x => ∑' k, B k (fun _ => x)) :=
    funext (jetKernelBranchingFormalSeries_sum B)
  rw [← he]
  exact jetKernelNonlinear_analyticOnNhd_of_operatorBounds
    (jetKernelBranchingFormalSeries B) lam hlam rfl rfl hB

/-- The primitive abstract datum family gives an analytic branching
map, with continuity and homogeneous bounds derived from its data.
This discharges the analytic-series step once the concrete family has
been constructed; it does not assert that missing concrete instance. -/
theorem jetKernelOneStep_abstract_analyticOnNhd [CompleteSpace F]
    {L X H : Type*} [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a τ lam : ℝ}
    (D : (k : ℕ) → JetKernelOneStepAbstractFamily E F L X H (k + 2) a τ lam)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 < lam) (hreserve : a + 4 * τ ≤ 1) :
    let B := fun k => (D k).continuous (by omega) ha hτ hlam.le hreserve
    AnalyticOnNhd ℂ (fun x => ∑' k, B k (fun _ => x))
      (Metric.eball (0 : E) (ENNReal.ofReal lam⁻¹)) := by
  dsimp only
  apply jetKernelBranching_analyticOnNhd_of_operatorBounds _ lam hlam
  intro k
  apply ((D k).continuous_norm_le (by omega) ha hτ hlam.le hreserve).trans_eq
  rw [jetKernelOneStepMajorant_eq]
  have hk : k + 2 - 1 = k + 1 := by omega
  simp only [hk, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_pow, mul_one]

/-- The normally convergent branching series has the sharp marked-series
Lipschitz bound on every closed small-activity ball. This is the endpoint
difference estimate used when propagating degree/range approximations. -/
theorem jetKernelBranching_lipschitz_of_operatorBounds [CompleteSpace F]
    (B : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
    (lam N : ℝ) (hlam : 0 < lam) (hsmall : lam * N ≤ 1)
    (hB : ∀ k, ‖B k‖ ≤ jetKernelOneStepMajorant k lam 1)
    (V W : E) (hV : ‖V‖ ≤ N) (hW : ‖W‖ ≤ N) :
    ‖(∑' k, B k (fun _ => V)) - (∑' k, B k (fun _ => W))‖ ≤
      4 * lam * N * ‖V - W‖ := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  let f := fun x : E => ∑' k, B k (fun _ => x)
  let df := fun x : E => ∑' k, jetKernelOneStepDiagonalDerivative (B k) x
  have hd (x : E) (hx : x ∈ Metric.closedBall (0 : E) N) :
      HasFDerivAt f (df x) x ∧ ‖df x‖ ≤ 4 * lam * N := by
    have hx' : ‖x‖ ≤ N := by simpa using hx
    obtain ⟨hd, hb⟩ := jetKernelOneStep_hasFDerivAt_series_of_operatorBounds
      B lam hlam hB x ((mul_le_mul_of_nonneg_left hx' hlam.le).trans hsmall)
    exact ⟨hd, hb.trans (mul_le_mul_of_nonneg_left hx' (by positivity))⟩
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hd x hx).1.hasFDerivWithinAt)
    (fun x hx => (hd x hx).2) (convex_closedBall (0 : E) N)
    (by simpa using hW) (by simpa using hV)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetKernelBranchingFormalSeries_sum`

```lean
theorem jetKernelBranchingFormalSeries_sum
 (B: (k: ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
 (x: E):
 (jetKernelBranchingFormalSeries B).sum x = ∑' k, B k (fun _ => x)
```

Quantifiers: every displayed binder, in its displayed order.
Ambient spaces: `E,F` are complex normed spaces; the analytic conclusions require `CompleteSpace F`.
Series carrier: `P` or `B` is the displayed family of actual continuous multilinear maps.
Coefficient assumptions: `hzero,hone,hP` or `hB`, when present, are exactly the absent arities and homogeneous bounds.
Abstract-family clause: `D` supplies the primitive abstract family, and `ha,hτ,hlam,hreserve` are its numerical regime.
All these are internal analytic constituents, not extra premises on a source-facing node.
Conclusion: the entire proposition after the final binder colon.

### `jetKernelNonlinear_radius_ge_of_operatorBounds`

```lean
theorem jetKernelNonlinear_radius_ge_of_operatorBounds
 (P: FormalMultilinearSeries ℂ E F) (lam: ℝ) (hlam: 0 < lam)
 (hzero: P 0 = 0) (hone: P 1 = 0)
 (hP: ∀ k, ‖P (k + 2)‖ ≤ jetKernelOneStepMajorant k lam 1):
 ENNReal.ofReal lam⁻¹ ≤ P.radius
```

Quantifiers: every displayed binder, in its displayed order.
Ambient spaces: `E,F` are complex normed spaces; the analytic conclusions require `CompleteSpace F`.
Series carrier: `P` or `B` is the displayed family of actual continuous multilinear maps.
Coefficient assumptions: `hzero,hone,hP` or `hB`, when present, are exactly the absent arities and homogeneous bounds.
Abstract-family clause: `D` supplies the primitive abstract family, and `ha,hτ,hlam,hreserve` are its numerical regime.
All these are internal analytic constituents, not extra premises on a source-facing node.
Conclusion: the entire proposition after the final binder colon.

### `jetKernelNonlinear_analyticOnNhd_of_operatorBounds`

```lean
theorem jetKernelNonlinear_analyticOnNhd_of_operatorBounds [CompleteSpace F]
 (P: FormalMultilinearSeries ℂ E F) (lam: ℝ) (hlam: 0 < lam)
 (hzero: P 0 = 0) (hone: P 1 = 0)
 (hP: ∀ k, ‖P (k + 2)‖ ≤ jetKernelOneStepMajorant k lam 1):
 AnalyticOnNhd ℂ P.sum (Metric.eball (0 : E) (ENNReal.ofReal lam⁻¹))
```

Quantifiers: every displayed binder, in its displayed order.
Ambient spaces: `E,F` are complex normed spaces; the analytic conclusions require `CompleteSpace F`.
Series carrier: `P` or `B` is the displayed family of actual continuous multilinear maps.
Coefficient assumptions: `hzero,hone,hP` or `hB`, when present, are exactly the absent arities and homogeneous bounds.
Abstract-family clause: `D` supplies the primitive abstract family, and `ha,hτ,hlam,hreserve` are its numerical regime.
All these are internal analytic constituents, not extra premises on a source-facing node.
Conclusion: the entire proposition after the final binder colon.

### `jetKernelBranching_analyticOnNhd_of_operatorBounds`

```lean
theorem jetKernelBranching_analyticOnNhd_of_operatorBounds [CompleteSpace F]
 (B: (k: ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
 (lam: ℝ) (hlam: 0 < lam)
 (hB: ∀ k, ‖B k‖ ≤ jetKernelOneStepMajorant k lam 1):
 AnalyticOnNhd ℂ (fun x => ∑' k, B k (fun _ => x))
 (Metric.eball (0 : E) (ENNReal.ofReal lam⁻¹))
```

Quantifiers: every displayed binder, in its displayed order.
Ambient spaces: `E,F` are complex normed spaces; the analytic conclusions require `CompleteSpace F`.
Series carrier: `P` or `B` is the displayed family of actual continuous multilinear maps.
Coefficient assumptions: `hzero,hone,hP` or `hB`, when present, are exactly the absent arities and homogeneous bounds.
Abstract-family clause: `D` supplies the primitive abstract family, and `ha,hτ,hlam,hreserve` are its numerical regime.
All these are internal analytic constituents, not extra premises on a source-facing node.
Conclusion: the entire proposition after the final binder colon.

### `jetKernelOneStep_abstract_analyticOnNhd`

```lean
theorem jetKernelOneStep_abstract_analyticOnNhd [CompleteSpace F]
 {L X H: Type*} [AddCommGroup X]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] {a τ lam: ℝ}
 (D: (k: ℕ) → JetKernelOneStepAbstractFamily E F L X H (k + 2) a τ lam)
 (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 < lam) (hreserve: a + 4 * τ ≤ 1):
 let B
```

Quantifiers: every displayed binder, in its displayed order.
Ambient spaces: `E,F` are complex normed spaces; the analytic conclusions require `CompleteSpace F`.
Series carrier: `P` or `B` is the displayed family of actual continuous multilinear maps.
Coefficient assumptions: `hzero,hone,hP` or `hB`, when present, are exactly the absent arities and homogeneous bounds.
Abstract-family clause: `D` supplies the primitive abstract family, and `ha,hτ,hlam,hreserve` are its numerical regime.
All these are internal analytic constituents, not extra premises on a source-facing node.
Conclusion: the entire proposition after the final binder colon.

### `jetKernelBranching_lipschitz_of_operatorBounds`

```lean
theorem jetKernelBranching_lipschitz_of_operatorBounds [CompleteSpace F]
 (B: (k: ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
 (lam N: ℝ) (hlam: 0 < lam) (hsmall: lam * N ≤ 1)
 (hB: ∀ k, ‖B k‖ ≤ jetKernelOneStepMajorant k lam 1)
 (V W: E) (hV: ‖V‖ ≤ N) (hW: ‖W‖ ≤ N):
 ‖(∑' k, B k (fun _ => V)) - (∑' k, B k (fun _ => W))‖ ≤
 4 * lam * N * ‖V - W‖
```

Quantifiers: every displayed binder, in order.
Hypotheses: precisely the displayed carrier, coefficient, support or numerical conditions.
Conclusion: the entire proposition after the last binder colon.
No completion of a source node is asserted.
-/
