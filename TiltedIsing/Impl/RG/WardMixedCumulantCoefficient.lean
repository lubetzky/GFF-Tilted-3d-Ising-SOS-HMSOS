-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardGaussianRepeatedProduct
import Mathlib.Tactic

/-! # Coefficient of the signed mixed receiving series -/

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference TwoBlock Packet7R1 PowerSeries

/-- The connected mixed coefficient has one factorial for the ordinary
vertices. Disconnected products are subtracted in the same shell. -/
theorem wardMixedStepLog_coeff_eq_cumulant {m : ℕ}
    (C : Fin m → ℂ) (X J K : Alg m)
    (hX : parityMap _ (splitAlg X) = splitAlg X)
    (hJ : parityMap _ (splitAlg J) = splitAlg J)
    (hK : parityMap _ (splitAlg K) = splitAlg K) (r : ℕ) :
    let S := markedStepLogSeries (partialWick C) X
    coeff r (S (J*K) - S J * S K) =
      phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.lastCases (splitAlg K) (Fin.lastCases (splitAlg J) (fun _ : Fin r => splitAlg X)))) := by
  intro S
  let E := Matrix.diagonal C
  let M (Y : GaussianExternalAlgebra m m) (k : ℕ) :=
    gaussianCovarianceJointCumulant E (Fin.lastCases Y (fun _ : Fin k => splitAlg X))
  let H := gaussianCovarianceJointCumulant E
    (Fin.lastCases (splitAlg K) (Fin.lastCases (splitAlg J) (fun _ : Fin r => splitAlg X)))
  have hP : parityMap _ (splitAlg (J*K)) = splitAlg (J*K) := by rw [map_mul, map_mul, hJ, hK]
  have hMark (Y : Alg m) (hY : parityMap _ (splitAlg Y) = splitAlg Y) (k : ℕ) :
      coeff k (S Y) = phiEmbed ((k.factorial : ℂ)⁻¹ • M (splitAlg Y) k) :=
    coeff_markedStepLogSeries_partialWick_eq_cumulant C X Y hX hY k
  have hMix := wardGaussianCumulant_repeated_productSlot E (splitAlg X) (splitAlg J)
    (splitAlg K) hX hJ hK r
  change M (splitAlg J * splitAlg K) r =
    H + ∑ k ∈ Finset.range (r+1), (r.choose k : ℂ) •
      (M (splitAlg J) k * M (splitAlg K) (r-k)) at hMix
  rw [map_sub, hMark (J*K) hP, map_mul, hMix, smul_add, map_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change phiEmbed ((r.factorial : ℂ)⁻¹ • H) + _ - _ = phiEmbed ((r.factorial : ℂ)⁻¹ • H)
  have hProd : phiEmbed ((r.factorial : ℂ)⁻¹ •
        ∑ k ∈ Finset.range (r+1), (r.choose k : ℂ) •
          (M (splitAlg J) k * M (splitAlg K) (r-k))) =
      ∑ k ∈ Finset.range (r+1), coeff k (S J) * coeff (r-k) (S K) := by
    rw [Finset.smul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hMark J hJ, hMark K hK, ← map_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 2
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hfac : (r.choose k : ℂ) * (k.factorial : ℂ) * ((r-k).factorial : ℂ) =
        (r.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have h₁ : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₂ : ((r-k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h₃ : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    linear_combination hfac
  rw [hProd]
  exact add_sub_cancel_right _ _

end TiltedIsing.Impl.RG.Weak51.WardMerger
