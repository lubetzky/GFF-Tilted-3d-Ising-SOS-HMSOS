-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import Mathlib.Analysis.SpecialFunctions.Exponential
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import Mathlib.Tactic

/-! # Berezin coefficient of the two retained pairs -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem exp_of_mul_self_eq_zero (U : Algebra 2) (hU : U * U = 0) :
    NormedSpace.exp U = 1 + U := by
  have h : U ^ 2 = 0 := by simpa only [pow_two] using hU
  rw [firstBulkNormedExp_eq_nilpotentExp U ⟨2,h⟩, IsNilpotent.exp_eq_sum h]
  simp [Finset.sum_range_succ]

private theorem berezin_pair_two_eq_zero (i : Fin 2) : berezin 2 (pair i i) = 0 := by
  let v : Fin 2 → GeneratorSpace 2 := ![blackVector i, whiteVector i]
  have h := berezin_ιMulti_eq_zero v (by norm_num)
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the coefficient readout of the zero-source
last-mode formula (Proposition 5.37 [`prop:last-mode-source-formula`]). The black-white pairs are in the
source orientation, whose product integrates to one. The two quadratic
coefficients `a` and `b` are the full coefficients, including the
terms `u₊` and `u₋`. The quartic coefficient is `v`.
The normalized integral is exactly `a * b + v`, including at a
singular twist or a vanishing quadratic coefficient. -/
theorem witnessLastMode_berezin_exp (a b v : ℂ) :
    berezin 2 (NormedSpace.exp
      (a • pair 0 0 + b • pair 1 1 + v • (pair 0 0 * pair 1 1))) = a*b + v := by
  let Bplus : Algebra 2 := pair 0 0
  let Bminus : Algebra 2 := pair 1 1
  let B := Bplus*Bminus
  have hplus : Bplus*Bplus = 0 := by
    simpa only [Bplus,pair,psiB,psiW,blackVector,whiteVector,pow_two] using
      generator_pair_sq_zero 2 (blackVector 0) (whiteVector 0)
  have hminus : Bminus*Bminus = 0 := by
    simpa only [Bminus,pair,psiB,psiW,blackVector,whiteVector,pow_two] using
      generator_pair_sq_zero 2 (blackVector 1) (whiteVector 1)
  have hcomm : Commute Bminus Bplus := pair_commute 1 1 Bplus
  have hplusB : Bplus*B = 0 := by dsimp [B]; rw [← mul_assoc,hplus,zero_mul]
  have hminusB : Bminus*B = 0 := by dsimp [B]; rw [← mul_assoc,hcomm.eq,mul_assoc,hminus,mul_zero]
  have hBB : B*B = 0 := by
    change (Bplus*Bminus)*B = 0
    rw [mul_assoc,hminusB,mul_zero]
  have hA : Commute (a • Bplus) (b • Bminus) := (hcomm.symm.smul_left a).smul_right b
  have hC : Commute (a • Bplus + b • Bminus) (v • B) :=
    (((pair_commute (n := 2) 0 0 B).smul_left a).add_left
      ((pair_commute (n := 2) 1 1 B).smul_left b)).smul_right v
  have hs (z : ℂ) (U : Algebra 2) (hu : U*U = 0) :
      (z • U)*(z • U) = 0 := by
    rw [smul_mul_assoc,mul_smul_comm,hu,smul_zero,smul_zero]
  change berezin 2 (NormedSpace.exp (a • Bplus + b • Bminus + v • B)) = _
  let +nondep : NormedAlgebra ℚ (Algebra 2) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [NormedSpace.exp_add_of_commute hC, NormedSpace.exp_add_of_commute hA,
    exp_of_mul_self_eq_zero _ (hs a _ hplus), exp_of_mul_self_eq_zero _ (hs b _ hminus),
    exp_of_mul_self_eq_zero _ (hs v _ hBB)]
  have hB : berezin 2 B = 1 := by
    simpa [B,Bplus,Bminus,List.ofFn_succ] using berezin_diagonal_pairs 2
  have hproduct : (1 + a • Bplus) * (1 + b • Bminus) =
      1 + b • Bminus + a • Bplus + (a*b) • B := by
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,mul_comm b a,B] <;> abel
  have he : (1 + a • Bplus) * (1 + b • Bminus) * (1 + v • B) =
      1 + b • Bminus + a • Bplus + (a*b) • B + v • B := by
    rw [hproduct]
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      hplusB,hminusB,hBB,smul_zero,add_zero] <;> abel
  rw [he]
  simp only [map_add,map_smul,berezin_one_of_pos (by norm_num : 0 < 2),
    show berezin 2 Bplus = 0 from berezin_pair_two_eq_zero 0,
    show berezin 2 Bminus = 0 from berezin_pair_two_eq_zero 1, hB, smul_eq_mul, mul_zero,
    zero_add,mul_one]

end TiltedIsing.Impl.Transfer
