-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardCarrierModulation
import TiltedIsing.Impl.Grassmann.Relabel
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Cauchy extraction of the mixed Ward insertion from scalar sources -/

public section

open Classical TiltedIsing.Impl.Grassmann
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.RG

private theorem referenceLattice_wardSourceCoefficient_norm_le
    {n : ℕ} (E : Algebra n →ₗ[ℂ] ℂ) (X : Algebra n)
    (hX : GrassmannEven X) (hX₀ : grassmannScalarPart n X = 0)
    (r C : ℝ) (hr : 0 < r) (m : ℕ)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ‖E (IsNilpotent.exp (z • X))‖ ≤ C) :
    ‖E (X ^ m)‖ ≤ m.factorial * C / r ^ m := by
  let M := (grassmannEvenPositiveSupports n).card + 1 + m + 1
  have hm : m < M := by dsimp [M]; omega
  have hnil : X ^ M = 0 := pow_eq_zero_of_le (by dsimp [M]; omega)
    (grassmannEven_zeroScalar_pow X hX hX₀)
  let f := fun z : ℂ => E (IsNilpotent.exp (z • X))
  let a := fun j : ℕ => (j.factorial : ℂ)⁻¹ * E (X ^ j)
  have hf : f = fun z => ∑ j ∈ Finset.range M, a j * z ^ j := by
    funext z
    unfold f
    rw [isNilpotent_exp_eq_finiteExp _ (by rw [smul_pow, hnil, smul_zero])]
    simp only [finiteExp, map_sum, smul_pow, map_smul, smul_eq_mul, a]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hderiv : iteratedDeriv m f 0 = E (X ^ m) := by
    rw [hf, iteratedDeriv_fun_sum (fun j _ => by fun_prop), Finset.sum_eq_single m]
    · rw [iteratedDeriv_const_mul_field (a m) (fun z : ℂ => z ^ m), iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
      change (m.factorial : ℂ)⁻¹ * E (X ^ m) * (m.factorial : ℂ) = E (X ^ m)
      have hmF : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      rw [mul_comm ((m.factorial : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ hmF, mul_one]
    · intro j _ hj
      rw [iteratedDeriv_const_mul_field (a j) (fun z : ℂ => z ^ j), iteratedDeriv_fun_pow_zero, ite_eq_right (Ne.symm hj)]
      simp
    · simp [hm]
  have hdiff : Differentiable ℂ f := by rw [hf]; fun_prop
  rw [← hderiv]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr
    hdiff.diffContOnCl fun z hz => hbound z (by simpa [Metric.mem_sphere, dist_eq_norm] using hz)

/-- A common bound on the two polarized source circles bounds the unnormalized mixed insertion.
The two curves use the sum and the difference of the marks, so one complex Cauchy estimate
on each curve suffices. -/
theorem referenceLatticeCarrierWardMixedInsertion_norm_le_of_sourceCircle
    (D : ReferenceLatticeCarrierDatum) (g : ℂ) (v : (ℤ × ℤ) → ℂ)
    (k : ℤ × ℤ) (chirality : Bool) (r C : ℝ) (hr : 0 < r)
    (hbound : ∀ z : ℂ, ‖z‖ = r → ∀ ε : Bool,
      ‖referenceLatticeCarrierPartition D g v
          {⟨chirality, k, z⟩, ⟨!chirality, -k, if ε then z else -z⟩}‖ ≤ C) :
    ‖referenceLatticeCarrierWardMixedInsertion D g v k chirality‖ ≤ C / r ^ 2 := by
  let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
  let K := referenceLatticeCarrierFullKernel D
  let G := gaussianExpectationLinearMap K (referenceLatticeCarrierFullKernelDet_ne_zero D)
  let I := referenceLatticeCarrierInteraction D g v
  let E : Algebra n →ₗ[ℂ] ℂ := G.comp (LinearMap.mulLeft ℂ (IsNilpotent.exp I))
  let X := referenceLatticeCarrierDensityFourier D chirality k
  let Y := referenceLatticeCarrierDensityFourier D (!chirality) (-k)
  let Z := fun ε : Bool => X + (if ε then (1 : ℂ) else -1) • Y
  have hI := referenceLatticeCarrierInteraction_even_zeroScalar D g v
  have hZE (ε : Bool) : GrassmannEven (Z ε) ∧ grassmannScalarPart _ (Z ε) = 0 := by
    have hS := referenceLatticeCarrierSourceInsertion_even_zeroScalar D
      {⟨chirality, k, 1⟩, ⟨!chirality, -k, if ε then 1 else -1⟩}
    have hne : (⟨chirality, k, (1 : ℂ)⟩ : ReferenceDensityTorusSourceTerm) ≠
        ⟨!chirality, -k, if ε then 1 else -1⟩ := by cases chirality <;> simp
    simpa [referenceLatticeCarrierSourceInsertion, Finset.sum_insert, hne, Z, X, Y] using hS
  have hf (ε : Bool) (z : ℂ) : E (IsNilpotent.exp (z • Z ε)) =
      referenceLatticeCarrierPartition D g v {⟨chirality, k, z⟩, ⟨!chirality, -k, if ε then z else -z⟩} := by
    let J : ReferenceDensityTorusSource := {⟨chirality, k, z⟩, ⟨!chirality, -k, if ε then z else -z⟩}
    have hJ := referenceLatticeCarrierSourceInsertion_even_zeroScalar D J
    have hne : (⟨chirality, k, z⟩ : ReferenceDensityTorusSourceTerm) ≠
        ⟨!chirality, -k, if ε then z else -z⟩ := by cases chirality <;> simp
    have hJZ : referenceLatticeCarrierSourceInsertion D J = z • Z ε := by
      cases ε <;>
        simp [J, Z, X, Y, hne, referenceLatticeCarrierSourceInsertion, Finset.sum_insert, smul_add]
    change G (IsNilpotent.exp I * IsNilpotent.exp (z • Z ε)) = _
    rw [gaussianExpectationLinearMap_apply, referenceLatticeCarrierPartition,
      grassmannExp_eq_nilpotent_exp, referenceLatticeCarrierInsertion,
      IsNilpotent.exp_add_of_commute (hI.1.commute _)
        (grassmannEven_zeroScalar_isNilpotent _ hI.1 hI.2)
        (grassmannEven_zeroScalar_isNilpotent _ hJ.1 hJ.2), hJZ]
  have hplus := referenceLattice_wardSourceCoefficient_norm_le E (Z true) (hZE true).1
    (hZE true).2 r C hr 2 (fun z hz => by rw [hf]; exact hbound z hz true)
  have hminus := referenceLattice_wardSourceCoefficient_norm_le E (Z false) (hZE false).1
    (hZE false).2 r C hr 2 (fun z hz => by rw [hf]; exact hbound z hz false)
  have hcomm : X * Y = Y * X := (bilinearForm_commute _ Y).eq
  have hpolar : Z true ^ 2 - Z false ^ 2 = (4 : ℂ) • (X * Y) := by
    change (X + (1 : ℂ) • Y) ^ 2 - (X + (-1 : ℂ) • Y) ^ 2 = _
    simp only [one_smul, neg_smul, pow_two, add_mul, mul_add, neg_mul, mul_neg, ← hcomm]
    module
  have hnorm : (4 : ℝ) * ‖E (X * Y)‖ ≤ 4 * C / r ^ 2 := by
    calc
      _ = ‖E (Z true ^ 2 - Z false ^ 2)‖ := by
        rw [hpolar, map_smul, norm_smul]
        norm_num
      _ ≤ ‖E (Z true ^ 2)‖ + ‖E (Z false ^ 2)‖ := by rw [map_sub]; exact norm_sub_le _ _
      _ ≤ _ := by
        apply (add_le_add hplus hminus).trans_eq
        norm_num
        ring
  have hread : referenceLatticeCarrierWardMixedInsertion D g v k chirality = E (X * Y) := by
    unfold referenceLatticeCarrierWardMixedInsertion referenceLatticeCarrierWardInsertion
    rw [grassmannExp_eq_nilpotent_exp]
    exact (gaussianExpectationLinearMap_apply _ _ _).symm
  rw [hread]
  apply (mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 4 by norm_num)).mp
  simpa only [mul_div_assoc] using hnorm

end TiltedIsing.Impl.RG
