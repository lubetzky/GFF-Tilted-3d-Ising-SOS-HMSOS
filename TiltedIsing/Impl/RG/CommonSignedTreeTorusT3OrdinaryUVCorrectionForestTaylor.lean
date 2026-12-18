-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVAbsorbedCorrectionRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionResidualTaylor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionResidualTaylor
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import Mathlib.Tactic

/-! # Compensator coefficients on a fixed UV forest -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory

variable {V : Type*} [Fintype V] [LinearOrder V] {q ne d : ℕ}
  (S : Finset (ForestPair V)) (b w : Fin q → V)
  (h : ContractionHistory q S.toList.length)

/-- Native residual forest interpolation with the covariance entry set to one. -/
@[expose] noncomputable def uvForestSlotWeight (i j : Fin (q - S.toList.length)) (t : S → ℝ) : ℂ :=
  wickResidualMatrix S b w (fun _ _ => 1) t h i j

private theorem continuous_uvForestSlotWeight (hS : S ∈ wickSpanningTrees)
    (i j : Fin (q - S.toList.length)) : Continuous (uvForestSlotWeight S b w h i j) := by
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  unfold uvForestSlotWeight wickResidualMatrix
  simp only [mul_one]
  exact Complex.continuous_ofReal.comp
    ((continuous_forestInterpolation hac (b (contractionResidualBlack h i))
      (w (contractionResidualWhite h j))).comp (continuous_forestEdgeParameters _ _ S))

/-- Integrated interpolation for one permutation of the original
residual slots. The partners and the forest cube are those of the
native contraction history. -/
@[expose] noncomputable def uvResidualPermutationIntegral
    (σ : Equiv.Perm (Fin (q - S.toList.length))) : ℂ :=
  ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    ∏ j, uvForestSlotWeight S b w h (σ j) j t

/-- The original residual integral as a polynomial in the covariance
entries, with the forest interpolation integrated on its fixed cube. -/
theorem outerResidualIntegral_eq_sum_permutationIntegrals (hS : S ∈ wickSpanningTrees)
    (C : Matrix (Fin q) (Fin q) ℂ) :
    outerResidualIntegral S b w h C =
      ∑ σ : Equiv.Perm (Fin (q - S.toList.length)),
        ((σ.sign : ℂ) * uvResidualPermutationIntegral S b w h σ) *
          ∏ j, C (contractionResidualBlack h (σ j)) (contractionResidualWhite h j) := by
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let weight (σ : Equiv.Perm (Fin (q - S.toList.length))) (t : S → ℝ) :=
    ∏ j, uvForestSlotWeight S b w h (σ j) j t
  let entries (σ : Equiv.Perm (Fin (q - S.toList.length))) :=
    ∏ j, C (contractionResidualBlack h (σ j)) (contractionResidualWhite h j)
  have hi (σ : Equiv.Perm (Fin (q - S.toList.length))) :
      IntegrableOn (fun t => ((σ.sign : ℂ) * entries σ) * weight σ t) cube :=
    Continuous.integrableOn_Icc (continuous_const.mul
      (continuous_finsetProd _ fun j _ => continuous_uvForestSlotWeight S b w h hS (σ j) j))
  calc
    _ = ∫ t in cube, ∑ σ : Equiv.Perm (Fin (q - S.toList.length)),
        ((σ.sign : ℂ) * entries σ) * weight σ t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      simp only [weight, entries, uvForestSlotWeight, wickResidualMatrix, mul_one,
        Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun σ _ => hi σ)]
      apply Finset.sum_congr rfl
      intro σ _
      rw [integral_const_mul]
      unfold weight uvResidualPermutationIntegral entries cube
      ring

/-- The polynomial row on the native history. Every selected line,
residual slot and ordered receiver uses the same compensator variable. -/
@[expose] noncomputable def uvTestedForestPolynomial (factor : ℂ) (endpoint : Fin ne → ℂ)
    (C : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (R : Fin d → Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (factor * ∏ v, endpoint v) *
    (∏ j, C (jetKernelOneStepHistoryBlackEmbedding h j)
      (jetKernelOneStepHistoryWhiteEmbedding h j)) *
    (∑ σ : Equiv.Perm (Fin (q - S.toList.length)),
      Polynomial.C ((σ.sign : ℂ) * uvResidualPermutationIntegral S b w h σ) *
        ∏ j, C (contractionResidualBlack h (σ j)) (contractionResidualWhite h j)) *
    ∏ l, R l

/-- Taylor readback of a tested native BBF history. The single coefficient
of the product distributes the compensator order over the selected lines,
the original residual slots, and the receiving factors. -/
theorem uvTestedForest_taylor
    (hS : S ∈ wickSpanningTrees) (factor : ℂ) (endpoint : Fin ne → ℂ)
    (C : ℂ → Matrix (Fin q) (Fin q) ℂ) (R : ℂ → Fin d → ℂ)
    (CP : Matrix (Fin q) (Fin q) (Polynomial ℂ)) (RP : Fin d → Polynomial ℂ) (n : ℕ)
    (hC : ∀ i j, AnalyticAt ℂ (fun z => C z i j) 0 ∧
      ∀ k ≤ n, iteratedDeriv k (fun z => C z i j) 0 = (k.factorial : ℂ) * (CP i j).coeff k)
    (hR : ∀ i, AnalyticAt ℂ (fun z => R z i) 0 ∧
      ∀ k ≤ n, iteratedDeriv k (fun z => R z i) 0 = (k.factorial : ℂ) * (RP i).coeff k) :
    AnalyticAt ℂ (fun z => outerBBFProduct S b w h factor endpoint (C z) * ∏ i, R z i) 0 ∧
      ∀ k ≤ n, iteratedDeriv k
        (fun z => outerBBFProduct S b w h factor endpoint (C z) * ∏ i, R z i) 0 =
          (k.factorial : ℂ) * (uvTestedForestPolynomial S b w h factor endpoint CP RP).coeff k := by
  have hf (z : ℂ) : outerBBFProduct S b w h factor endpoint (C z) * (∏ i, R z i) =
      (factor * ∏ v, endpoint v) *
        (∏ j, C z (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)) *
        (∑ σ : Equiv.Perm (Fin (q - S.toList.length)),
          ((σ.sign : ℂ) * uvResidualPermutationIntegral S b w h σ) *
            ∏ j, C z (contractionResidualBlack h (σ j)) (contractionResidualWhite h j)) *
        ∏ l, R z l := by
    rw [outerBBFProduct, torusFirstStep_contractionCovarianceProduct_eq_selectedLines,
      outerResidualIntegral_eq_sum_permutationIntegrals S b w h hS]
    rfl
  simp_rw [hf]
  exact agreesThrough_mul (agreesThrough_mul (agreesThrough_mul
    (agreesThrough_const _ n) (agreesThrough_prod Finset.univ _ _ (fun _ _ => hC _ _)))
    (agreesThrough_sum Finset.univ _ _ (fun _ _ =>
      agreesThrough_mul (agreesThrough_const _ n)
        (agreesThrough_prod Finset.univ _ _ (fun _ _ => hC _ _)))))
    (agreesThrough_prod Finset.univ _ _ (fun _ _ => hR _))

end TiltedIsing.Impl.RG.Packet3
