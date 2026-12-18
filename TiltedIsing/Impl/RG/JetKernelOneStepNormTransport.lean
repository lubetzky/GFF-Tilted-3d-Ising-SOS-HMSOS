-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepAlternatingMass
public import TiltedIsing.Impl.RG.JetKernelOneStepRescaling
import Mathlib.Tactic

/-!
# Exact transport of concrete norms to ordered sector masses

Eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
These identities retain the full jet sum, factorials, field normalization,
and current spatial/next engineering scales. All sums are ENNReal sums.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The concrete degree norm equals the ordered mass
with its exact factorial. The first anchor is fixed only in the norm.
There is no finite-norm or input/output estimate assumption. -/
theorem JetKernel.degreeNorm_eq_orderedMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    K.degreeNorm κ s n = (Nat.factorial (n + 2) : ENNReal)⁻¹ *
      jetKernelOneStepOrderedMass (K.value (n + 2)) κ s := by
  unfold degreeNorm jetKernelOneStepOrderedMass
  congr 1
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
  simp only [add_zero]

/-- Pre-trimming has exactly one factor `1/2` per jet
on the rescaled coefficient, while its spatial weight stays at `s`.
All derivative sectors are summed together, without a factor per label. -/
theorem JetKernel.pretrimDegreeNorm_eq_orderedMass {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    K.pretrimDegreeNorm κ s n = (Nat.factorial (n + 2) : ENNReal)⁻¹ *
      jetKernelOneStepOrderedMass
        (fun a x => (1 / 2 : ℂ) ^ jetWordOrder a * K.value (n + 2) a x) κ s := by
  unfold pretrimDegreeNorm jetKernelOneStepOrderedMass
  congr 1
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro a
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  apply tsum_congr
  intro z
  simp only [sector, add_zero, norm_mul, norm_pow, norm_div, norm_one,
    Complex.norm_ofNat, div_pow, one_pow]
  congr 1
  ring

/-- Normalize the whole carrier by `ζ` before measuring
the pre-trimming degree. The exact factor is one `ζ⁻¹` per field pair;
the remaining jet powers stay inside the actual ordered mass. -/
theorem JetKernel.normalize_pretrimDegreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (ζ : ℂ) (κ s : ℝ) (n : ℕ) :
    (K.normalize ζ).pretrimDegreeNorm κ s n =
      ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 2) / 2)‖) * K.pretrimDegreeNorm κ s n := by
  unfold pretrimDegreeNorm
  have he (a : Fin (n + 2) → JetLeg) :
      ((K.normalize ζ).sector (n + 2) a).pinnedNorm
        (fun z => (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val) =
      ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 2) / 2)‖) *
        (K.sector (n + 2) a).pinnedNorm
          (fun z => (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val) := by
    rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0,
      RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
    simp only [RenormalizedCovariantKernel.anchorMass, sector, normalize,
      norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_left]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left]
  ring

/-- A scalar acts by its exact modulus in the mixed-scale degree norm. -/
theorem JetKernel.smul_pretrimDegreeNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (κ s : ℝ) (n : ℕ) :
    (K.smul c).pretrimDegreeNorm κ s n =
      ENNReal.ofReal ‖c‖ * K.pretrimDegreeNorm κ s n := by
  unfold pretrimDegreeNorm
  have he (a : Fin (n + 2) → JetLeg) :
      ((K.smul c).sector (n + 2) a).pinnedNorm
        (fun z => (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val) =
      ENNReal.ofReal ‖c‖ * (K.sector (n + 2) a).pinnedNorm
        (fun z => (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val) := by
    rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0,
      RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
    simp only [RenormalizedCovariantKernel.anchorMass, sector, smul,
      norm_mul, mul_assoc, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_left]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left]
  ring

/-- A sector vanishing on its whole carrier has zero pre-trimming mass. -/
theorem JetKernel.pretrimDegreeNorm_eq_zero_of_value_zero
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ s : ℝ) (n : ℕ)
    (hK : ∀ a x, K.value (n + 2) a x = 0) :
    K.pretrimDegreeNorm κ s n = 0 := by
  simp [pretrimDegreeNorm, RenormalizedCovariantKernel.pinnedNorm,
    RenormalizedCovariantKernel.anchorMass, sector, hK]

/-- A fixed datum has one output degree. The full
pre-trimming norm is exactly that degree mass times its engineering
factor. This also applies after normalization and the branching scalar. -/
theorem JetKernel.pretrimNorm_eq_of_singleDegree
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (n : ℕ)
    (hK : ∀ k, k ≠ n + 2 → ∀ a x, K.value k a x = 0) :
    K.pretrimNorm κ ρ s =
      ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        K.pretrimDegreeNorm κ s n := by
  unfold pretrimNorm
  apply tsum_eq_single n
  intro j hj
  rw [K.pretrimDegreeNorm_eq_zero_of_value_zero κ s j (hK _ (by omega)), mul_zero]

end TiltedIsing.Impl.RG
