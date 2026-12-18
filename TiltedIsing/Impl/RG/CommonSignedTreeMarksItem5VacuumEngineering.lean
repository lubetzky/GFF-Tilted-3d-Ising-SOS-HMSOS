-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumColorCount
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover

import TiltedIsing.Impl.RG.JetKernelOneStepNormalizedContraction
import Mathlib.Tactic

/-! # Degree and scale accounting for the physical vacuum history -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At fixed allocated source word, the field-free engineering weight
converts the physical tree and Gram product to the counted degree
weights. The sibling factorial and source allocation are separate and
all the input degree factorials come from the physical datum. -/
theorem item5_vacuumHistory_engineering
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1))
    {b s c₁ cΓ : ℝ} (hb : 0 < b) (hs : 0 < s) (hΓ : 0 < cΓ) :
    let role := jetKernelOneStepInputRole d.selection
      (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
    let q := firstTreeRoleCount role .fastBlack
    r ≤ q →
    s ^ ((e.length : ℝ) - 2) * ‖jetKernelOneStepDatumNormalization d.family‖ *
      ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) =
      (c₁ / cΓ) ^ r * ∏ i,
        (Real.sqrt cΓ / b) ^ (d.degree i + 2) *
          (sineBranchDegreeWeight b s (d.degree i + 2) * s ^ (subword e owner i).length) := by
  intro role q hqr
  let f (i : Fin (r + 1)) := d.degree i + 2
  let m (i : Fin (r + 1)) := (subword e owner i).length
  let P := ∏ i, ((f i).factorial : ℝ)
  have hf : (∑ i, f i) = q + q := d.sum_degree_eq
  have hm : (∑ i, m i) = e.length := item5_sum_subword_length e owner
  have hP : ‖jetKernelOneStepDatumNormalization d.family‖ = P⁻¹ := by
    simpa only [P, f, d.length, d.vacuum, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, norm_one, one_div] using jetKernelOneStep_datum_normalization_norm d.family (1 : ℂ)
  have hsum : (∑ i, ((f i : ℝ) / 2 - 2)) = (q : ℝ) - 2 * (r + 1) := by
    have hcast : (∑ i, (f i : ℝ)) = (q : ℝ) + q := by exact_mod_cast hf
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hcast]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hprod : (∏ i, (Real.sqrt cΓ / b) ^ f i *
      (sineBranchDegreeWeight b s (f i) * s ^ m i)) =
        cΓ ^ q * P⁻¹ * s ^ ((q : ℝ) - 2 * (r + 1)) * s ^ e.length := by
    have hterm (i : Fin (r + 1)) :
        (Real.sqrt cΓ / b) ^ f i * (sineBranchDegreeWeight b s (f i) * s ^ m i) =
        (Real.sqrt cΓ) ^ f i * (((f i).factorial : ℝ)⁻¹ *
          s ^ ((f i : ℝ) / 2 - 2)) * s ^ m i := by
      unfold sineBranchDegreeWeight
      rw [div_pow]
      field_simp [hb.ne']
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hf]
    have hΓ' : (Real.sqrt cΓ) ^ (2 * q) = cΓ ^ q := by
      rw [pow_mul, Real.sq_sqrt hΓ.le]
    rw [show q + q = 2 * q by omega, hΓ']
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← Real.rpow_sum_of_pos hs,
      hsum, Finset.prod_pow_eq_pow_sum, hm]
    unfold P
    ring
  have hg : (cΓ * s) ^ (q - r) * (c₁ / s) ^ r =
      (c₁ / cΓ) ^ r * (cΓ ^ q * (s ^ (q - r) / s ^ r)) := by
    have hq : q = q - r + r := by omega
    rw [mul_pow, div_pow, div_pow]
    have hc : cΓ ^ q = cΓ ^ (q - r) * cΓ ^ r := by
      rw [← pow_add, ← hq]
    rw [hc]
    field_simp [hs.ne', hΓ.ne']
  change s ^ ((e.length : ℝ) - 2) * ‖jetKernelOneStepDatumNormalization d.family‖ *
    ((cΓ * s) ^ (q - r) * (c₁ / s) ^ r) =
    (c₁ / cΓ) ^ r * ∏ i, (Real.sqrt cΓ / b) ^ f i *
      (sineBranchDegreeWeight b s (f i) * s ^ m i)
  rw [hP, hg, hprod]
  have he :
      s ^ ((e.length : ℝ) - 2) * (s ^ (q - r) / s ^ r) =
        s ^ ((q : ℝ) - 2 * (r + 1)) * s ^ e.length := by
    rw [← Real.rpow_natCast s (q - r), ← Real.rpow_natCast s r,
      ← Real.rpow_sub hs, ← Real.rpow_add hs,
      ← Real.rpow_natCast s e.length, ← Real.rpow_add hs, Nat.cast_sub hqr]
    congr 1
    ring
  calc
    _ = (c₁ / cΓ) ^ r * (cΓ ^ q * P⁻¹ *
        (s ^ ((e.length : ℝ) - 2) * (s ^ (q - r) / s ^ r))) := by ring
    _ = _ := by rw [he]; ring

end TiltedIsing.Impl.RG.Packet3
