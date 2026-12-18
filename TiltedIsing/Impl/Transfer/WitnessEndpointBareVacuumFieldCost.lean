-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumDatum
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # The physical normalization of a field-free endpoint contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- Restoring the incoming physical coordinates in a vacuum block costs
only the internal Gram-to-field ratio. There is no outgoing jet or
field normalization (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareVacuum_inverseNorm
    {r : ℕ} (a : SourceRGVacuumColorDatum r) (ρ s cGram : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hcGram : 0 < cGram) :
    let q := firstTreeRoleCount (jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))) .fastBlack
    ‖((∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
      (((cGram * s : ℝ) : ℂ)⁻¹) ^ q)⁻¹‖ =
      (Real.sqrt cGram / ρ) ^ (q + q) := by
  intro q
  have hdegree : (∑ i, (a.degree i + 2)) = q + q :=
    witnessEndpoint_vacuum_total_degree a
  rw [norm_inv, norm_mul, norm_prod, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (mul_pos hcGram hs)]
  have h (i : Fin r) : ‖((ρ ^ (a.degree i + 2) *
      (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)‖ =
      ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hdegree,
    pow_add (Real.sqrt s), ← mul_pow (Real.sqrt s), Real.mul_self_sqrt hs.le,
    pow_add (Real.sqrt cGram / ρ), ← mul_pow (Real.sqrt cGram / ρ)]
  have hc : Real.sqrt cGram / ρ * (Real.sqrt cGram / ρ) = cGram / ρ ^ 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hcGram.le, pow_two]
  rw [hc, pow_add ρ, ← mul_pow ρ, ← mul_pow, ← mul_pow, ← inv_pow]
  congr 1
  field_simp

/-- The already summed branching majorant specializes exactly to the
vacuum tree count when a retained occurrence has weight zero. -/
theorem witnessEndpoint_bareVacuum_countedBranching
    {r : ℕ} (f : Fin r → ℕ) (t Λ : ℝ) :
    jetKernelOneStepCountedBranching f 0 t Λ =
      (4 * Λ ^ (r - 1) / (r.factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ) * ∏ i, t ^ f i := by
  unfold jetKernelOneStepCountedBranching
  rw [Finset.sum_eq_single (0 : Fin r → ℕ)]
  · simp only [Pi.zero_apply, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      mul_one, one_mul, ← mul_assoc]
  · intro e _ he
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact he (funext h)
    have hz : (∏ j, ((f j).choose (e j) : ℝ) * (0 : ℝ) ^ e j * t ^ (f j - e j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [zero_pow hi, mul_zero, zero_mul])
    rw [hz, mul_zero]
  · simp [Fintype.mem_piFinset]

end TiltedIsing.Impl.Transfer
