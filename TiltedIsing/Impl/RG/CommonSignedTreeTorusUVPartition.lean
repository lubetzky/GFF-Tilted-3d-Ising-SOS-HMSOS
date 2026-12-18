-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic

/-! # Recovering the finite incoming polynomial from its UV connected part

The finite model supplies its partition polynomial before the shell is
integrated. Its scalar is factored separately from the connected
interaction in the normalization of Lemma 5.27 [`lem:moving-first-integration`]; Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped PowerSeries.WithPiTopology

/-- The finite connected logarithm of a unit-vacuum even polynomial
recovers that polynomial by exterior exponentiation. -/
theorem finiteVolume_exp_connectedInteraction {n : ℕ} (Z : Algebra n)
    (hZ : GrassmannEven Z) (hz : grassmannScalarPart n Z = 1) :
    IsNilpotent (finiteVolumeConnectedInteraction Z) ∧
      IsNilpotent.exp (finiteVolumeConnectedInteraction Z) = Z := by
  let rationalUniform : UniformSpace ℚ := ⊥
  let A := Algebra.even n
  let evenUniform : UniformSpace A := ⊥
  let evenSmul : ContinuousSMul ℚ A := DiscreteTopology.instContinuousSMul ℚ A
  let a : A := ⟨Z - 1, A.sub_mem hZ A.one_mem⟩
  let k := (Finset.univ : Finset (Finset (Fin (2 * n)))).card + 1
  have hscalar : grassmannScalarPart n (a : Algebra n) = 0 := by
    change grassmannScalarPart n (Z - 1) = 0
    rw [map_sub, hz, referenceUV_scalarPart_one, sub_self]
  have ha : a ^ k = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_zero]
    apply pow_eq_zero_of_le ?_ (grassmannEven_zeroScalar_pow _ a.property hscalar)
    exact Nat.succ_le_succ (Finset.card_le_card (Finset.subset_univ _))
  let ev := PowerSeries.aeval (R := ℚ) (IsNilpotent.isTopologicallyNilpotent ⟨k, ha⟩)
  let b := ev (PowerSeries.log ℚ)
  have hZb : (b : Algebra n) = finiteVolumeConnectedInteraction Z := by
    change ((ev (PowerSeries.log ℚ) : A) : Algebra n) = _
    rw [show ev = PowerSeries.aeval (IsNilpotent.isTopologicallyNilpotent ⟨k, ha⟩) from rfl,
      PowerSeries.aeval_eq_sum, tsum_eq_sum (s := (Finset.range k).erase 0)]
    · change (Algebra.even n).val (∑ i ∈ (Finset.range k).erase 0,
        PowerSeries.coeff i (PowerSeries.log ℚ) • a ^ i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [PowerSeries.coeff_log, ite_eq_right (Finset.mem_erase.mp hi).1]
      change (Algebra.even n).val (((-1 : ℚ) ^ (i + 1) / (i : ℚ)) • a ^ i) = _
      rw [map_rat_smul, map_pow]
      let q : ℚ := (-1 : ℚ) ^ (i + 1) / (i : ℚ)
      change q • (Z - 1) ^ i = _
      calc
        _ = (q : ℂ) • (Z - 1) ^ i := (ratCast_smul_eq ℂ ℚ q _).symm
        _ = _ := by
          dsimp only [q]
          push_cast
          rw [show i + 1 = i - 1 + 2 by have := (Finset.mem_erase.mp hi).1; omega, pow_add]
          norm_num
    · intro i hi
      by_cases h : i = 0
      · simp [h]
      · rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun hlt => hi (Finset.mem_erase.mpr
          ⟨h, Finset.mem_range.mpr hlt⟩))) ha, smul_zero]
  have hbScalar : grassmannScalarPart n (b : Algebra n) = 0 := by
    rw [hZb, finiteVolumeConnectedInteraction, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hpos := Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1
    have hpow : grassmannScalarPart n ((Z - 1) ^ i) =
        (grassmannScalarPart n (Z - 1)) ^ i := by
      simp only [grassmannScalarPart_eq_augmentation, AlgHom.toLinearMap_apply, map_pow]
    rw [map_smul, hpow, show grassmannScalarPart n (Z - 1) = 0 from hscalar,
      zero_pow hpos.ne', smul_zero]
  have hb : IsNilpotent b := by
    obtain ⟨i, hi⟩ := grassmannEven_zeroScalar_isNilpotent _ b.property hbScalar
    exact ⟨i, Subtype.ext (by simpa only [Subalgebra.coe_pow, Subalgebra.coe_zero] using hi)⟩
  have hx : ev PowerSeries.X = a := by simp [ev, PowerSeries.coe_aeval]
  have hcomp : ev.comp (PowerSeries.substAlgHom (PowerSeries.HasSubst.log (A := ℚ))) =
      PowerSeries.aeval (R := ℚ) hb.isTopologicallyNilpotent := by
    rw [PowerSeries.substAlgHom_eq_aeval,
      PowerSeries.comp_aeval (PowerSeries.HasSubst.log (A := ℚ)).hasEval
        (ε := ev) (PowerSeries.continuous_aeval _)]
  have hb' := hb
  obtain ⟨i, hi⟩ := hb'
  have heval : PowerSeries.aeval (R := ℚ) hb.isTopologicallyNilpotent
      (PowerSeries.exp ℚ) = IsNilpotent.exp b := by
    rw [IsNilpotent.exp_eq_sum hi, PowerSeries.aeval_eq_sum,
      tsum_eq_sum (s := Finset.range i)]
    · simp [PowerSeries.coeff_exp, Algebra.algebraMap_self, one_div]
    · intro j hj
      rw [pow_eq_zero_of_le (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))) hi, smul_zero]
  have hexp : IsNilpotent.exp b = a + 1 := by
    rw [← heval, ← hcomp, AlgHom.comp_apply,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_exp_log, map_add, hx, map_one, add_comm]
  constructor
  · exact hZb ▸ hb.map (Algebra.even n).val
  · rw [← hZb]
    change IsNilpotent.exp ((Algebra.even n).val b) = Z
    rw [← IsNilpotent.map_exp hb (Algebra.even n).val, hexp]
    change (Z - 1) + 1 = Z
    exact sub_add_cancel Z 1

/-- The UV vacuum and the vacuum of a subsequent unnormalized regular
shell multiply. The shell uses a normalized Gaussian functional, and
the surviving polynomial is computed with the same field maps. -/
theorem finiteVolumeShellMoment_eq_uvVacuum_smul {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (ξ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (Z : Algebra n) (hZ : GrassmannEven Z) (hz : grassmannScalarPart n Z ≠ 0) :
    let u := grassmannScalarPart n Z
    let V := finiteVolumeConnectedInteraction (u⁻¹ • Z)
    IsNilpotent V ∧ finiteVolumeShellMoment C ξ ψ Z =
      u • finiteVolumeShellMoment C ξ ψ (IsNilpotent.exp V) := by
  intro u V
  have hunit : grassmannScalarPart n (u⁻¹ • Z) = 1 := by
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hz
  obtain ⟨hV, he⟩ := finiteVolume_exp_connectedInteraction (u⁻¹ • Z) (hZ.smul u⁻¹) hunit
  refine ⟨hV, ?_⟩
  change finiteVolumeShellMoment C ξ ψ Z =
    u • finiteVolumeShellMoment C ξ ψ (IsNilpotent.exp (finiteVolumeConnectedInteraction (u⁻¹ • Z)))
  rw [he]
  simp only [finiteVolumeShellMoment, map_smul, smul_smul]
  rw [mul_inv_cancel₀ hz, one_smul]

end TiltedIsing.Impl.RG.Packet3
