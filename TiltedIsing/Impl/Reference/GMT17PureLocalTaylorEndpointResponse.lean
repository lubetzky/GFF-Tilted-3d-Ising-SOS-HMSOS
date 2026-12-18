-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries
import TiltedIsing.Impl.RG.FiniteTorusPrescribedEvenBridge
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Endpoint replacements in a shell logarithm

The difference between input representatives at the same covariance
expands into a sum of connected cumulants with exactly one difference
endpoint. The perturbative factorial is retained in every term.
This is the endpoint part of the response in GMT20 §6.4.1
(arXiv:1904.07526) and the finite-size induction of Appendix B.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

/-- Mixed shell cumulant with the same normalization as the diagonal
logarithm coefficient. -/
@[expose] noncomputable def siteMixedLogCoefficient (C : Matrix (Fin d) (Fin d) ℂ)
    {r : ℕ} (W : Fin (r+1) → Algebra d) : Algebra d :=
  ((r+1).factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C (fun i => diagSub d (W i))

private noncomputable def siteMixedLogMap (C : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (r+1) => Algebra d) (Algebra d) :=
  ((r+1).factorial : ℂ)⁻¹ •
    (gaussianJointCumulantVertexMultilinear (V := Fin (r+1)) (n := d+d) (d := d)
      (Dimers.windowGaussianKernel C.transpose)
      (Dimers.windowGaussianKernel_det_ne_zero C.transpose)).compLinearMap
        (fun _ => (gaussianOccurrenceLift (n := d) (d := d)).toLinearMap.comp (diagSub d).toLinearMap)

private theorem siteMixedLogMap_apply (C : Matrix (Fin d) (Fin d) ℂ)
    {r : ℕ} (W : Fin (r+1) → Algebra d) :
    siteMixedLogMap C r W = siteMixedLogCoefficient C W := by
  simp only [siteMixedLogMap, siteMixedLogCoefficient, smul_apply,
    MultilinearMap.compLinearMap_apply, gaussianJointCumulantVertexMultilinear_apply,
    gaussianCovarianceJointCumulant, LinearMap.comp_apply, AlgHom.toLinearMap_apply]

/-- The difference of two diagonal coefficients is the sum of the
mixed coefficients for the successive single endpoint replacements. -/
theorem siteLogCoefficient_sub_eq_sum_endpointReplacements (C : Matrix (Fin d) (Fin d) ℂ)
    (r : ℕ) (W V : Algebra d) :
    siteLogCoefficient C W (r+1) - siteLogCoefficient C V (r+1) =
      ∑ i : Fin (r+1), siteMixedLogCoefficient C
        (fun j => if j < i then W else if i = j then W - V else V) := by
  have h := (siteMixedLogMap C r).map_sub_map_piecewise
    (fun _ => W) (fun _ => V) Finset.univ
  simpa only [siteMixedLogMap_apply, siteMixedLogCoefficient, siteLogCoefficient,
    Finset.piecewise_univ, Finset.mem_univ, true_implies] using h

/-- Every mixed coefficient expands over the same incoming support
tuples as the diagonal coefficient, with separate input activities. -/
theorem siteMixedLogCoefficient_eq_sum (C : Matrix (Fin d) (Fin d) ℂ)
    {r : ℕ} (W : Fin (r+1) → Algebra d) :
    siteMixedLogCoefficient C W =
      ∑ τ : Fin (r+1) → Finset (Fin (2*d)),
        (∏ i, (monomialBasis d).repr (W i) (τ i)) • siteMixedLogCoefficient C
          (fun i => monomialBasis d (τ i)) := by
  let M := siteMixedLogMap C r
  have hW : W = fun i => ∑ S, (monomialBasis d).repr (W i) S • monomialBasis d S :=
    funext fun i => ((monomialBasis d).sum_repr (W i)).symm
  simp only [← siteMixedLogMap_apply]
  calc
    M W = M (fun i => ∑ S, (monomialBasis d).repr (W i) S • monomialBasis d S) :=
      congrArg M hW
    _ = _ := by
      rw [M.map_sum]
      exact Finset.sum_congr rfl fun τ _ => M.map_smul_univ _ _

/-- A uniformly bounded mixed endpoint term leads to a summable
response of the nonlinear tail at the same shell. The factor from the
number of possible endpoints costs at most (6ρ) for (ρ ≤ 1/2). -/
theorem norm_tsum_siteLogCoefficient_tail_sub_le_of_endpointBounds
    (C : Matrix (Fin d) (Fin d) ℂ) (W V : Algebra d) (p : Algebra d →ₗ[ℂ] ℂ)
    {E ρ : ℝ} (hE : 0 ≤ E) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hmark : ∀ (n : ℕ) (i : Fin (n+2)), ‖p (siteMixedLogCoefficient C
      (fun j => if j < i then W else if i = j then W - V else V))‖ ≤ E * ρ^(n+1)) :
    ‖∑' n : ℕ, p (siteLogCoefficient C W (n+2) - siteLogCoefficient C V (n+2))‖ ≤
      6 * E * ρ := by
  have hhalf : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have hsum : HasSum (fun n : ℕ => ((n : ℝ)+2) * (1/2 : ℝ)^n) 6 := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hhalf).add
      ((hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left 2)
    convert h using 1
    · funext n
      ring
    · norm_num
  have hbound (n : ℕ) :
      ‖p (siteLogCoefficient C W (n+2) - siteLogCoefficient C V (n+2))‖ ≤
        (E * ρ) * (((n : ℝ)+2) * (1/2 : ℝ)^n) := by
    rw [show n+2 = (n+1)+1 by omega, siteLogCoefficient_sub_eq_sum_endpointReplacements, map_sum]
    calc
      _ ≤ ∑ _i : Fin (n+2), E * ρ^(n+1) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hmark n i)
      _ = (E * ρ) * (((n : ℝ)+2) * ρ^n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_ofNat, pow_succ]
        ring
      _ ≤ _ := by gcongr
  exact (norm_tsum_le_tsum_norm
    ((hsum.mul_left (E * ρ)).summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)).trans
    ((Summable.tsum_le_tsum hbound
      ((hsum.mul_left (E * ρ)).summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)
      (hsum.mul_left (E * ρ)).summable).trans_eq
      ((hsum.mul_left (E * ρ)).tsum_eq.trans (by ring)))

end TiltedIsing.Impl.Reference.SiteCluster
