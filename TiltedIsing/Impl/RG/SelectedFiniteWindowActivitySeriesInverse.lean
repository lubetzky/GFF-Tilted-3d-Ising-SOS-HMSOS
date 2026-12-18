-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import TiltedIsing.Impl.RG.ReferenceUVFormalShellFlow
import TiltedIsing.Impl.RG.SharpTwoEdgeWardPartitionMajorant
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarActivityEnvelope

/-! # Summable inverses of normalized finite-window moment series -/

public section

open PowerSeries

namespace TiltedIsing.Impl.RG

/-- The formal exponential of the negative connected series gives an
inverse whose coefficients are absolutely summable in the same norm. -/
theorem firstSourceMomentSeries_inverse_of_summableLog
    {A : Type*} [NormedCommRing A] [NormOneClass A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (F : PowerSeries A) (hF : constantCoeff F = 1)
    (hs : Summable (fun n => ‖firstSourceOrdinaryLogCoefficient F n‖)) :
    ∃ I : PowerSeries A, F * I = 1 ∧ Summable (fun n => ‖coeff n I‖) := by
  let S := logOf F
  have hS : constantCoeff S = 0 := constantCoeff_logOf hF
  have hSN : constantCoeff (-S) = 0 := by rw [map_neg, hS, neg_zero]
  have hEq : (PowerSeries.exp A).subst S = F := referenceUV_formalExp_formalLog hF
  refine ⟨(PowerSeries.exp A).subst (-S), ?_, ?_⟩
  · have hSub := HasSubst.of_constantCoeff_zero' hS
    have hSubNeg := HasSubst.of_constantCoeff_zero' hSN
    have hneg : (evalNegHom (PowerSeries.exp A)).subst S =
        (PowerSeries.exp A).subst (-S) := by
      ext n
      rw [coeff_subst' hSub, coeff_subst' hSubNeg]
      apply finsum_congr
      intro r
      have hp : (-S)^r = (-1 : A)^r • S^r := by
        rw [← neg_one_smul A S, smul_pow]
      rw [evalNegHom, coeff_rescale, hp, coeff_smul]
      simp only [smul_eq_mul]
      ring
    rw [← hEq, ← hneg, ← subst_mul hSub, exp_mul_exp_neg_eq_one, ← coe_substAlgHom hSub, map_one]
  · have hss : Summable (fun n => ‖coeff n (-S)‖) := by
      simpa only [map_neg, norm_neg, S, ← ordinaryLog_eq_coeff_logOf F hF] using hs
    have h := (Equiv.prodComm ℕ ℕ).summable_iff.mpr (firstSourceBanachSeries_exp_absolute (-S) hss)
    obtain ⟨hf,hf'⟩ := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp h
    refine hf'.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [coeff_exp_subst_eq_sum (-S) hSN n]
    exact (norm_sum_le _ _).trans ((hf n).sum_le_tsum _ fun _ _ => norm_nonneg _)

end TiltedIsing.Impl.RG
