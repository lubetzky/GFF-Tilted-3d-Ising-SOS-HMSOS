-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TiltedIsing.Impl.RG.ReferenceUVLabeledLog
import Mathlib.Tactic

/-! # Formal logarithms for the higher-source Taylor identity -/

public section

open PowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem referenceLattice_derivative_logOf_mul
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : PowerSeries R) (h0 : constantCoeff f = 1) :
    PowerSeries.derivative (logOf f) * f = PowerSeries.derivative f := by
  have hs : HasSubst (f - 1) :=
    HasSubst.of_constantCoeff_zero' (by rw [map_sub, h0, map_one, sub_self])
  have hlog := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := R))
  rw [map_mul, map_one, map_add, map_one, coe_substAlgHom, subst_X hs, add_sub_cancel] at hlog
  rw [logOf_eq, derivative_subst hs, map_sub, Derivation.map_one_eq_zero, sub_zero,
    mul_right_comm, hlog, one_mul]

/-- The formal log respects multiplication of series normalized at the
origin, also when the coefficients lie in a source polynomial algebra. -/
theorem referenceLattice_formalLog_mul
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (f g : PowerSeries R) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  have hd : PowerSeries.derivative (logOf (f * g)) =
      PowerSeries.derivative (logOf f + logOf g) := by
    have hf' := referenceLattice_derivative_logOf_mul f hf
    have hg' := referenceLattice_derivative_logOf_mul g hg
    have hfg' := referenceLattice_derivative_logOf_mul (f * g) hfg
    have he : (PowerSeries.derivative (logOf (f * g)) -
        PowerSeries.derivative (logOf f + logOf g)) * (f * g) = 0 := by
      rw [sub_mul, hfg', map_add, add_mul,
        show derivative (logOf f) * (f * g) = (derivative (logOf f) * f) * g by ac_rfl,
        show derivative (logOf g) * (f * g) = f * (derivative (logOf g) * g) by ac_rfl, hf', hg',
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    have hu : IsUnit (f * g) := isUnit_iff_constantCoeff.mpr (by simp [hfg])
    exact sub_eq_zero.mp (hu.mul_right_cancel (he.trans (zero_mul _).symm))
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      map_add, constantCoeff_logOf hfg, constantCoeff_logOf hf, constantCoeff_logOf hg, add_zero]
  | succ n =>
    have he := congrArg (coeff n) hd
    simp only [coeff_derivative] at he
    have hu : IsUnit ((n + 1 : ℕ) : R) := by
      rw [← map_natCast (algebraMap ℚ R)]
      exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).map _
    exact hu.mul_right_cancel (by simpa only [Nat.cast_add, Nat.cast_one] using he)

/-- A finite Taylor polynomial of the normalized logarithm already
contains every coefficient up to its truncation degree. -/
theorem referenceLattice_formalLog_coeff_finiteLog
    {R : Type*} [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    [IsScalarTower ℚ ℂ R]
    (f : PowerSeries R) (hf : constantCoeff f = 1) {n M : ℕ} (hn : n ≤ M) :
    coeff n (logOf f) = coeff n (referenceUV_finiteLog M (f - 1)) := by
  classical
  have h0 : constantCoeff (f - 1) = 0 := by simp [hf]
  have ht (k : ℕ) (hk : n < k) : coeff n ((f - 1) ^ k) = 0 := by
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr h0
    rw [hq, mul_pow, coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hk)]
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' h0), referenceUV_finiteLog,
    map_sum, finsum_eq_sum_of_support_subset]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hsign : (-1 : ℂ) ^ (k + 1) = (-1 : ℂ) ^ (k - 1) := by
      rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
      simp
    simp only [coeff_log, ite_eq_right hk0, Algebra.algebraMap_eq_smul_one, smul_eq_mul,
      coeff_smul, smul_mul_assoc, one_mul]
    rw [← IsScalarTower.algebraMap_smul ℂ, map_div₀, map_pow, map_neg, map_one,
      map_natCast, hsign]
  · intro k hk
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range]
    have hk' := Function.mem_support.mp hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hk' (by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_log, zero_smul])
    refine ⟨hk0, Nat.lt_succ_of_le ?_⟩
    by_contra! hm
    exact hk' (by rw [ht k (hn.trans_lt hm), smul_zero])

end TiltedIsing.Impl.RG
