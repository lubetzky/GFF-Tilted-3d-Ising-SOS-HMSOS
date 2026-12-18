-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVDangerousInduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # Dimensional weights in the UV shell bound

The carry changes the dimensional weight exactly. The linear
contraction bound keeps the two powers supplied by the first
contracted pair.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Dimension of one surviving fermion and source sector, in the
normalization used. -/
@[expose] noncomputable def referenceUV_sectorDimension (f q : ℕ) : ℝ :=
  2 - (f : ℝ)/2 - (q : ℝ)

/-- The change of scale contributes the exact dimensional factor Corollary 1. This calculation is independent of the coupling
order and of the pinned position measure. -/
theorem referenceUV_shell_dimension_weight (h : ℝ) (f q : ℕ) :
    (2 : ℝ)^(-(h-1)*referenceUV_sectorDimension f q) =
      (2 : ℝ)^(referenceUV_sectorDimension f q) *
        (2 : ℝ)^(-h*referenceUV_sectorDimension f q) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- The dimensional part of the irrelevant carry costs at most one
half in both the one-shell bound and its difference estimate. -/
theorem referenceUV_irrelevantCarry_dimension_weight (h : ℝ) (f q : ℕ)
    (hf : 2 ≤ f) (heven : Even f)
    (h20 : (f,q) ≠ (2,0)) (h40 : (f,q) ≠ (4,0)) (h21 : (f,q) ≠ (2,1)) :
    (2 : ℝ)^(-(h-1)*referenceUV_sectorDimension f q) ≤
      (1/2 : ℝ) * (2 : ℝ)^(-h*referenceUV_sectorDimension f q) := by
  rw [referenceUV_shell_dimension_weight]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hd : referenceUV_sectorDimension f q ≤ -1 :=
    referenceUV_irrelevant_dimension_le_neg_one f q hf heven h20 h40 h21
  calc
    _ ≤ (2 : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd
    _ = _ := by norm_num

/-- Sum all choices of the contracted fields after reserving one
contracted pair. The input has `f+2` fermions and `i+2` of them
are contracted in summand `i`. -/
theorem referenceUV_linearShell_binomial_reserve (f : ℕ) (a τ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    (∑ i ∈ Finset.range (f+1), ((f+2).choose (i+2) : ℝ) * a^(f-i) * τ^(i+2)) ≤
      ((f+2).choose 2 : ℝ) * τ^2 * (a+τ)^f := by
  have hchoose (i : ℕ) : (f+2).choose (i+2) ≤ (f+2).choose 2 * f.choose i := by
    have hp : 0 < (i+2).choose 2 := Nat.choose_pos (by omega)
    have he := Nat.choose_mul (n := f+2) (k := i+2) (s := 2) (by omega)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at he
    rw [← he]
    exact Nat.le_mul_of_pos_right _ hp
  calc
    _ ≤ ∑ i ∈ Finset.range (f+1),
        ((f+2).choose 2 : ℝ) * (f.choose i : ℝ) * a^(f-i) * τ^(i+2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hc : ((f+2).choose (i+2) : ℝ) ≤ ((f+2).choose 2 : ℝ) * (f.choose i : ℝ) :=
        by exact_mod_cast hchoose i
      gcongr
    _ = _ := by
      rw [add_comm a τ, add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
      ring

end TiltedIsing.Impl.RG
