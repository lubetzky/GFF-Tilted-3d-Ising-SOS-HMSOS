-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWinding
import Mathlib.Tactic

/-! # Signed comparison and absolute winding mass for a first-step image expansion

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Closing constraints on the quotient split the signed
sum. Extract the spatial reserve from the positive mass before summing
the winding terms. The representation of the torus cumulant by the
common image expansion is a separate hypothesis of the comparison.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Absolute mass of the winding family, summed before cancellation
over all image assignments and over the quotient row. -/
theorem finiteVolumeWinding_absoluteFamily_le
    {Q ι : Type*} [Fintype Q] (mark : Q → ι → Prop)
    (f : Q → ι → ℂ) (weight : Q → ℝ) (length : Q → ι → ℝ)
    (c N s : ℝ) (hc : 0 ≤ c) (hw : ∀ q, 0 ≤ weight q)
    (hlength : ∀ q i, mark q i → Real.sqrt (N * s) ≤ length q i)
    (hf : ∀ q, Summable (fun i => Real.exp (c * length q i) * ‖f q i‖)) :
    (∑ q, weight q * (∑' i, if mark q i then ‖f q i‖ else 0)) ≤
      Real.exp (-c * Real.sqrt (N * s)) *
        ∑ q, weight q * (∑' i, Real.exp (c * length q i) * ‖f q i‖) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [mul_left_comm (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (hw q)
  rw [← tsum_mul_left]
  have hs := (hf q).mul_left (Real.exp (-c * Real.sqrt (N * s)))
  have ht (i : ι) : (if mark q i then ‖f q i‖ else 0) ≤
      Real.exp (-c * Real.sqrt (N * s)) * (Real.exp (c * length q i) * ‖f q i‖) := by
    split_ifs with hi
    · rw [← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (norm_nonneg _)
      apply Real.one_le_exp
      linarith [mul_le_mul_of_nonneg_left (hlength q i hi) hc]
    · positivity
  exact (hs.of_nonneg_of_le (fun i => by split_ifs <;> positivity) ht).tsum_le_tsum ht hs

/-- Once the actual torus coefficient and periodized bulk coefficient
are put on a common signed BBF image carrier, the quotient closing
constraint gives the exact signed identification. The winding estimate
controls the sum of the absolute values of its marked family. -/
theorem torusFirstStep_signed_comparison_of_imageExpansion
    {Q ι E : Type*} [Fintype Q]
    (Γ : AddSubgroup (ℤ × ℤ)) (torus bulk : Q → ℂ)
    (net : Q → ι → E → ℤ × ℤ) (f : Q → ι → ℂ)
    (weight : Q → ℝ) (length : Q → ι → ℝ) (c N s B : ℝ)
    (hc : 0 ≤ c) (hw : ∀ q, 0 ≤ weight q)
    (htorus : ∀ q, torus q = ∑' i,
      if ∀ e, (net q i e : (ℤ × ℤ) ⧸ Γ) = 0 then f q i else 0)
    (hbulk : ∀ q, bulk q = ∑' i, if ∀ e, net q i e = 0 then f q i else 0)
    (hlen : ∀ q i, (∀ e, (net q i e : (ℤ × ℤ) ⧸ Γ) = 0) →
      (∃ e, net q i e ≠ 0) → Real.sqrt (N * s) ≤ length q i)
    (hf : ∀ q, Summable (fun i => ‖f q i‖))
    (hfweighted : ∀ q, Summable (fun i => Real.exp (c * length q i) * ‖f q i‖))
    (hB : (∑ q, weight q * (∑' i, Real.exp (c * length q i) * ‖f q i‖)) ≤ B) :
    let mark : Q → ι → Prop := fun q i =>
      (∀ e, (net q i e : (ℤ × ℤ) ⧸ Γ) = 0) ∧ ∃ e, net q i e ≠ 0
    (∀ q, torus q = bulk q + ∑' i, if mark q i then f q i else 0) ∧
    (∑ q, weight q * (∑' i, if mark q i then ‖f q i‖ else 0)) ≤
      B * Real.exp (-c * Real.sqrt (N * s)) := by
  dsimp only
  constructor
  · intro q
    rw [htorus q, hbulk q]
    exact finiteVolumeWinding_split_closing_constraints Γ (net q) (f q) (hf q)
  · have hm := finiteVolumeWinding_absoluteFamily_le
      (fun q i => (∀ e, (net q i e : (ℤ × ℤ) ⧸ Γ) = 0) ∧ ∃ e, net q i e ≠ 0)
      f weight length c N s hc hw (fun q i hi => hlen q i hi.1 hi.2) hfweighted
    have h := hm.trans ((mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le).trans_eq
      (mul_comm _ _))
    convert h using 1
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    apply tsum_congr
    intro i
    by_cases hmark : (∀ e, (net q i e : (ℤ × ℤ) ⧸ Γ) = 0) ∧ ∃ e, net q i e ≠ 0 <;>
      simp [hmark]

end TiltedIsing.Impl.RG
