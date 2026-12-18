-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTwoEdgeCandidateBridge
public import TiltedIsing.Impl.RG.MixedDensityWardCandidate
public import TiltedIsing.Impl.RG.Elementary
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic

/-! # Transport of the continuum two-edge leading terms

§5.7.2 [`sec:height-covariance`]. The reference density and mass terms have
different decay powers. A bounded multiplier and a unit-modulus
mass phase preserve their error estimates.
-/

public section

namespace TiltedIsing.Impl.RG

/-- Combine the bounded density multiplier and the phase-weighted
mass multiplier at a separated point, with the continuum errors
of (4.17) and (4.19). -/
theorem sharpTwoEdgeReferencePair_of_GMT20Asymptotics
    (P : GMT20WardTorusParameters) (B : ℂ)
    (hτ : |gmt20ReferenceTau (referenceTwoEdgeChart P).Δ.val P.bareQuartic| < 1)
    (h : GMT20ReferenceTwoEdgeAsymptoticsCandidate (referenceTwoEdgeChart P)
      (referenceTwoEdgeCutoffs P) P.bareQuartic B hτ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω : Bool, ∀ x : ℝ × ℝ, x ≠ 0 →
      ∃ Sd Sm : ℂ,
        ReferenceTwoEdgeCutoffLimit P false ω ω x Sd ∧
        ReferenceTwoEdgeCutoffLimit P true ω (!ω) x Sm ∧
        ∀ (d m phase : ℂ), ‖phase‖ = 1 →
          let D : ℂ := 1 / ((4 * Real.pi ^ 2 * P.wavefunction.val ^ 2 *
            (1 - referenceTwoEdgeTau P ^ 2) : ℝ) * referenceTwoEdgePhi P ω x ^ 2)
          let M : ℂ := B / ((4 * Real.pi ^ 2 * P.wavefunction.val ^ 2 *
            ‖referenceTwoEdgePhi P ω x‖ ^ (2 * referenceTwoEdgeNu P) : ℝ) : ℂ)
          ‖(d * Sd + m * phase * Sm) - (d * D + m * phase * M)‖ ≤
            ‖d‖ * (C * momentumNorm x ^ (-3 : ℝ)) +
              ‖m‖ * (C * momentumNorm x ^ (-(2 + 1 / 2) : ℝ)) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun ω x hx => ?_⟩
  obtain ⟨Sd, Sm, hdLim, hmLim, hd, hm⟩ := h ω x hx
  refine ⟨Sd, Sm, (referenceTwoEdgeCutoffs_hasLimit_iff _ _ _ _ _ _).mp hdLim,
    (referenceTwoEdgeCutoffs_hasLimit_iff _ _ _ _ _ _).mp hmLim, fun d m phase hPhase => ?_⟩
  dsimp only
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
  · rw [norm_mul, norm_mul, hPhase, mul_one]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)

/-- The comparison-shell estimate at §5.7.2 [`sec:height-covariance`] implies a
summable spatial remainder at the weaker requested exponent. -/
theorem sharpTwoEdgeComparisonRemainder_pointwise_of_shellBound
    {rate κ c A : ℝ} (hκ : 0 ≤ κ) (hRate : 2 + κ ≤ rate)
    (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → ∀ D : ℕ → ℂ,
      (∀ j, ‖D j‖ ≤ A * dyadicSourceTerm rate c R j) →
      Summable (fun j => ‖D j‖) ∧
        ‖∑' j, D j‖ ≤ C * (1 + R) ^ (-(2 + κ)) := by
  have hRate₀ : 0 < rate := by linarith
  obtain ⟨C, hC⟩ := eq_dyadic_source_sum rate c hRate₀ hc
  have hWeight : Summable (dyadicWeight rate) := by
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hExp : -rate * Real.log 2 < 0 := by nlinarith
    convert Real.summable_exp_nat_mul_iff.mpr hExp using 1
    ext j
    unfold dyadicWeight
    congr 1
    ring
  refine ⟨A * max 0 C, by positivity, fun R hR D hD => ?_⟩
  have hTerm : Summable (dyadicSourceTerm rate c R) := by
    apply hWeight.of_nonneg_of_le
    · intro j
      unfold dyadicSourceTerm dyadicWeight
      positivity
    · intro j
      unfold dyadicSourceTerm
      apply mul_le_of_le_one_right
      · unfold dyadicWeight
        positivity
      · rw [Real.exp_le_one_iff, neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hc.le (Real.sqrt_nonneg _))
  have hNorm := (hTerm.mul_left A).of_nonneg_of_le (fun _ => norm_nonneg _) hD
  refine ⟨hNorm, (norm_tsum_le_tsum_norm hNorm).trans ?_⟩
  calc
    _ ≤ ∑' j, A * dyadicSourceTerm rate c R j :=
      hNorm.tsum_le_tsum hD (hTerm.mul_left A)
    _ ≤ A * (C * polyDecay rate R) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC R hR) hA
    _ ≤ A * max 0 C * (1 + R) ^ (-(2 + κ)) := by
      rw [polyDecay_eq_rpow rate R hR, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hA
      calc
        _ ≤ max 0 C * (1 + R) ^ (-rate) := by gcongr; exact le_max_right 0 C
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (le_max_left _ _)

/-- Uniform form of the comparison-remainder estimate for a
family of shells indexed by the edge separation. -/
theorem sharpTwoEdgeComparisonRemainder_of_shellBound
    {rate κ c A : ℝ} (hκ : 0 ≤ κ) (hRate : 2 + κ ≤ rate)
    (hc : 0 < c) (hA : 0 ≤ A)
    (D : ℝ → ℕ → ℂ)
    (hD : ∀ R : ℝ, 0 ≤ R → ∀ j, ‖D R j‖ ≤ A * dyadicSourceTerm rate c R j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R →
      Summable (fun j => ‖D R j‖) ∧
        ‖∑' j, D R j‖ ≤ C * (1 + R) ^ (-(2 + κ)) := by
  obtain ⟨C, hC, h⟩ := sharpTwoEdgeComparisonRemainder_pointwise_of_shellBound hκ hRate hc hA
  exact ⟨C, hC, fun R hR => h R hR (D R) (hD R hR)⟩

/-- The equal-chirality amplitude has the rank-one factorization
used to define the edge amplitudes at §5.7.2 [`sec:height-covariance`]. -/
theorem sharpTwoEdge_rankOneAmplitude (a b u v : ℂ) :
    (Complex.sqrt a * (u / b)) * (Complex.sqrt a * (v / b)) =
      a * (u / b) * (v / b) := by
  calc
    _ = (Complex.sqrt a) ^ 2 * (u / b) * (v / b) := by ring
    _ = _ := by simp [Complex.sqrt]

end TiltedIsing.Impl.RG
