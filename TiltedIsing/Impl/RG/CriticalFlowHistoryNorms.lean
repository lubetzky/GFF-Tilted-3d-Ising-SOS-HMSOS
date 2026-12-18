-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowDefs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Basic

/-!
# Critical-flow history norms

The weighted quadratic history norm, quartic increment norm, and small-ball estimate are the
definitions in §5.4.2 [`sec:critical-flow`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-! ### `sec:critical-flow#history-norms` -/

/-- The dyadic critical-history weight `2^(r j)` for the source value `r=1/8`
(§5.4.2 [`sec:critical-flow`]). -/
noncomputable def criticalFlowHistoryWeight (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ (criticalHistoryExponent)) ^ j

/-- The maximum of the finite-dimensional sup norms of the Fermi-labelled complex constant and
linear jets `(ν_j,v_j)` (§5.4.2 [`sec:critical-flow`]). -/
noncomputable def criticalFlowQuadraticCoefficientNorm {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (q : (Iν → ℂ) × (Iv → ℂ)) : ℝ := max ‖q.1‖ ‖q.2‖

/-- The source history carrier with a finite weighted increment norm for the real quartic
history. Its quadratic history is unrestricted; its extended supremum is defined on the whole
carrier (§5.4.2 [`sec:critical-flow`]). -/
structure CriticalFlowHistory (Iν Iv : Type*) [Fintype Iν] [Fintype Iv] where
  q : CriticalQuadraticHistory Iν Iv
  lambda : ℕ → ℝ
  lambdaIncrementWeightedBounded : BddAbove
    (Set.range fun j => criticalFlowHistoryWeight j *
      |lambda (j + 1) - lambda j|)

/-- The source norm `‖q‖_r = sup_j 2^(rj)|q_j|`
(§5.4.2 [`sec:critical-flow`]). It is valued in the extended reals so the definition remains the supremum on
the whole sequence carrier; finiteness is not assumed by the independent small-ball estimate. -/
noncomputable def criticalFlowQuadraticHistoryNorm {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (H : CriticalFlowHistory Iν Iv) : ENNReal :=
  ⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j *
    criticalFlowQuadraticCoefficientNorm (H.q j))

/-- The source increment norm `‖λ‖_{inc,r} = sup_j 2^(rj)|λ_{j+1}-λ_j|`
(§5.4.2 [`sec:critical-flow`]). -/
noncomputable def criticalFlowQuarticIncrementNorm {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (H : CriticalFlowHistory Iν Iv) : ℝ :=
  sSup (Set.range fun j => criticalFlowHistoryWeight j *
    |H.lambda (j + 1) - H.lambda j|)

/-- The geometric-series constant `c_r=(1-2^{-r})^{-1}` with the source exponent `r=1/8`
(§5.4.2 [`sec:critical-flow`]). -/
noncomputable def criticalFlowHistoryDecayConstant : ℝ :=
  (1 - (2 : ℝ) ^ (-criticalHistoryExponent))⁻¹

/-- The unweighted supremum of the quartic history used in the source small-ball inclusion. -/
noncomputable def criticalFlowQuarticSupNorm {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (H : CriticalFlowHistory Iν Iv) : ℝ :=
  sSup (Set.range fun j => |H.lambda j|)

private theorem criticalFlowHistoryWeight_pos (j : ℕ) :
    0 < criticalFlowHistoryWeight j := by
  unfold criticalFlowHistoryWeight
  exact pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _

private theorem criticalFlowHistoryDecayRatio_pos :
    0 < (2 : ℝ) ^ (-criticalHistoryExponent) := by
  exact Real.rpow_pos_of_pos (by norm_num) _

private theorem criticalFlowHistoryDecayRatio_lt_one :
    (2 : ℝ) ^ (-criticalHistoryExponent) < 1 := by
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · norm_num
  · unfold criticalHistoryExponent
    norm_num

private theorem criticalFlowHistoryWeight_inv_pow (j : ℕ) :
    (criticalFlowHistoryWeight j)⁻¹ =
      ((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j := by
  rw [criticalFlowHistoryWeight, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_pow]

private theorem criticalFlowHistoryIncrementNorm_nonneg {Iν Iv : Type*}
    [Fintype Iν] [Fintype Iv] (H : CriticalFlowHistory Iν Iv) :
    0 ≤ criticalFlowQuarticIncrementNorm H := by
  have hentry : 0 ≤ criticalFlowHistoryWeight 0 *
      |H.lambda (0 + 1) - H.lambda 0| :=
    mul_nonneg (le_of_lt (criticalFlowHistoryWeight_pos 0)) (abs_nonneg _)
  exact hentry.trans (le_csSup H.lambdaIncrementWeightedBounded ⟨0, rfl⟩)

private theorem criticalFlowHistoryLambda_pointwise
    {Iν Iv : Type*} [Fintype Iν] [Fintype Iv] (H : CriticalFlowHistory Iν Iv)
    (t : ℝ) (ht : H.lambda 0 = t) (j : ℕ) :
    |H.lambda j| ≤ |t| + criticalFlowHistoryDecayConstant *
      criticalFlowQuarticIncrementNorm H := by
  let ρ : ℝ := (2 : ℝ) ^ (-criticalHistoryExponent)
  have hρpos : 0 < ρ := by simpa [ρ] using criticalFlowHistoryDecayRatio_pos
  have hρlt : ρ < 1 := by simpa [ρ] using criticalFlowHistoryDecayRatio_lt_one
  have hnormnonneg : 0 ≤ criticalFlowQuarticIncrementNorm H :=
    criticalFlowHistoryIncrementNorm_nonneg H
  have htel : H.lambda j - H.lambda 0 =
      ∑ k ∈ Finset.range j, (H.lambda (k + 1) - H.lambda k) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Finset.sum_range_succ]
        rw [← ih]
        ring
  have hsumAbs : |H.lambda j - H.lambda 0| ≤
      ∑ k ∈ Finset.range j, |H.lambda (k + 1) - H.lambda k| := by
    rw [htel]
    exact Finset.abs_sum_le_sum_abs _ _
  have hgeom : (∑ k ∈ Finset.range j, ρ ^ k) ≤
      criticalFlowHistoryDecayConstant := by
    have hsum :=
      (summable_geometric_of_lt_one (le_of_lt hρpos) hρlt).sum_le_tsum
        (Finset.range j) (fun k _ => pow_nonneg (le_of_lt hρpos) _)
    rw [tsum_geometric_of_lt_one (le_of_lt hρpos) hρlt] at hsum
    simpa [ρ, criticalFlowHistoryDecayConstant] using hsum
  have hsumDiff : (∑ k ∈ Finset.range j,
      |H.lambda (k + 1) - H.lambda k|) ≤
      criticalFlowQuarticIncrementNorm H * criticalFlowHistoryDecayConstant := by
    calc
      _ ≤ ∑ k ∈ Finset.range j,
          criticalFlowQuarticIncrementNorm H * ρ ^ k := by
        apply Finset.sum_le_sum
        intro k hk
        have hentry : criticalFlowHistoryWeight k *
            |H.lambda (k + 1) - H.lambda k| ≤
            criticalFlowQuarticIncrementNorm H :=
          le_csSup H.lambdaIncrementWeightedBounded ⟨k, rfl⟩
        have hinv : (criticalFlowHistoryWeight k)⁻¹ = ρ ^ k := by
          simpa [ρ] using criticalFlowHistoryWeight_inv_pow k
        have hwpos := criticalFlowHistoryWeight_pos k
        have hentry' : |H.lambda (k + 1) - H.lambda k| *
            criticalFlowHistoryWeight k ≤ criticalFlowQuarticIncrementNorm H := by
          simpa [mul_comm] using hentry
        have hdiv := (le_div_iff₀ hwpos).2 hentry'
        rw [div_eq_mul_inv, hinv] at hdiv
        exact hdiv
      _ = criticalFlowQuarticIncrementNorm H *
          (∑ k ∈ Finset.range j, ρ ^ k) := by rw [Finset.mul_sum]
      _ ≤ criticalFlowQuarticIncrementNorm H * criticalFlowHistoryDecayConstant :=
        mul_le_mul_of_nonneg_left hgeom hnormnonneg
  calc
    |H.lambda j| = |H.lambda 0 + (H.lambda j - H.lambda 0)| := by
      congr 1
      ring
    _ ≤ |H.lambda 0| + |H.lambda j - H.lambda 0| := by
      simpa [Real.norm_eq_abs] using
        (norm_add_le (H.lambda 0) (H.lambda j - H.lambda 0))
    _ ≤ |t| + ∑ k ∈ Finset.range j,
          |H.lambda (k + 1) - H.lambda k| := by
      rw [ht]
      rw [ht] at hsumAbs
      exact add_le_add le_rfl hsumAbs
    _ ≤ |t| + criticalFlowQuarticIncrementNorm H *
          criticalFlowHistoryDecayConstant := by
      exact add_le_add le_rfl hsumDiff
    _ = |t| + criticalFlowHistoryDecayConstant *
          criticalFlowQuarticIncrementNorm H := by ring

/-! The graph node's single source declaration. -/

/-- The critical history norms and small-ball inclusion are exactly those displayed at
§5.4.2 [`sec:critical-flow`]. -/
theorem criticalFlowHistoryNorms_sourceFormula
    {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (H : CriticalFlowHistory Iν Iv) (t : ℝ) (ht : H.lambda 0 = t) :
    criticalFlowQuadraticHistoryNorm H =
        ⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j *
          criticalFlowQuadraticCoefficientNorm (H.q j)) ∧
      criticalFlowQuarticIncrementNorm H =
        sSup (Set.range fun j => criticalFlowHistoryWeight j *
          |H.lambda (j + 1) - H.lambda j|) ∧
      criticalFlowHistoryDecayConstant =
        (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))⁻¹ ∧
      criticalFlowQuarticSupNorm H ≤ |t| +
        criticalFlowHistoryDecayConstant * criticalFlowQuarticIncrementNorm H := by
  have hpoint : ∀ j, |H.lambda j| ≤ |t| +
      criticalFlowHistoryDecayConstant * criticalFlowQuarticIncrementNorm H :=
    fun j => criticalFlowHistoryLambda_pointwise H t ht j
  have hbounded : BddAbove (Set.range fun j => |H.lambda j|) := by
    refine ⟨|t| + criticalFlowHistoryDecayConstant *
      criticalFlowQuarticIncrementNorm H, ?_⟩
    rintro x ⟨j, rfl⟩
    exact hpoint j
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold criticalFlowHistoryDecayConstant
    rw [← criticalFlowHistoryExponents_sourceChoice.1]
  · unfold criticalFlowQuarticSupNorm
    exact csSup_le (Set.range_nonempty _) (by
      rintro x ⟨j, rfl⟩
      exact hpoint j)

end TiltedIsing.Impl.RG

/-!
## `sec:critical-flow#history-norms`

Verbatim Lean declaration:

```lean
theorem criticalFlowHistoryNorms_sourceFormula
    {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (H : CriticalFlowHistory Iν Iv) (t : ℝ) (ht : H.lambda 0 = t) :
    criticalFlowQuadraticHistoryNorm H =
        ⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j *
          criticalFlowQuadraticCoefficientNorm (H.q j)) ∧
      criticalFlowQuarticIncrementNorm H =
        sSup (Set.range fun j => criticalFlowHistoryWeight j *
          |H.lambda (j + 1) - H.lambda j|) ∧
      criticalFlowHistoryDecayConstant =
        (1 - (2 : ℝ) ^ (-(1 / 8 : ℝ)))⁻¹ ∧
      criticalFlowQuarticSupNorm H ≤ |t| +
        criticalFlowHistoryDecayConstant * criticalFlowQuarticIncrementNorm H
```

* Histories `q_j=(ν_j,v_j)` and `λ_j`: `H.q` and `H.lambda`; the carrier records finite
  Fermi-label types `Iν` and `Iv`, with each jet a function into `ℂ`. The first jet is the
  source's constant jet divided by `s_j`, and the second is its linear jet. The quadratic
  coefficient norm is the maximum of their finite-dimensional sup norms. The history
  supremum is extended-real-valued, so the small-ball conclusion has no unrelated quadratic
  boundedness premise.
* Scale `j≥0`: the `ℕ` indices in both range suprema.
* `r=1/8`: `criticalFlowHistoryWeight` uses `criticalHistoryExponent`, fixed at `1/8` by the
  `criticalFlowHistoryExponents_sourceChoice` theorem.
* `‖q‖_r`: the first equality, as an extended-real supremum so no finiteness premise on `q`
  enters the small-ball inclusion.
* `‖λ‖_{inc,r}`: the second equality.
* `c_r=(1-2^{-r})^{-1}`: the third equality.
* Initial value `λ₀=t`: `ht`.
* Small-ball inclusion `sup_j |λ_j|≤|t|+c_r‖λ‖_{inc,r}`: the final inequality.
-/

