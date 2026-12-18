-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
public import TiltedIsing.Impl.RG.ShortMemoryExponents
import Mathlib.Tactic

/-!
# Constant-one transport of an unchanged jet sector

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The kernel itself is unchanged.
Only the derivative scale and the spatial weight change.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Halving the scale pays exactly one factor `2⁻¹` per derivative,
with no convolution constant. -/
theorem JetKernel.sectorNorm_halve_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    K.sectorNorm κ (s / 2) n a ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ jetWordOrder a) * K.sectorNorm κ s n a := by
  rw [K.sectorNorm_eq_at κ (s / 2) n a 0,
    K.sectorNorm_eq_at κ s n a 0, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hw := jetPositionWeight_scale_mono z.val hκ (show s / 2 ≤ s by linarith)
  have hp : (s / 2) ^ jetWordOrder a =
      (1 / 2 : ℝ) ^ jetWordOrder a * s ^ jetWordOrder a := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hp]
  have hh := mul_le_mul_of_nonneg_left hw
    (mul_nonneg (norm_nonneg (K.value (n + 1) a (fun i => z.val i + 0)))
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (jetWordOrder a))
        (pow_nonneg hs (jetWordOrder a))))
  simpa only [Nat.cast_add, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using hh

/-- Normalization multiplies each sector by its exact modulus; the
unchanged carry has no cost from sampling or trimming. -/
theorem JetKernel.normalize_sectorNorm_halve_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (ζ : ℂ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    (K.normalize ζ).sectorNorm κ (s / 2) n a ≤
      (ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 1) / 2)‖) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ jetWordOrder a)) * K.sectorNorm κ s n a := by
  rw [K.normalize_sectorNorm]
  exact (mul_le_mul_right (K.sectorNorm_halve_le κ s hκ hs n a) _).trans_eq
    (mul_assoc _ _ _).symm

/-- Irrelevance supplies exactly the localization orders used in the
source degree reserve, without an additional premise on a nonzero sector. -/
theorem JetKernel.IsIrrelevant.wordOrder_ge {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) {n : ℕ} {a : Fin n → JetLeg}
    {x : Fin n → ℤ × ℤ} (hx : K.value n a x ≠ 0) :
    shortMemoryLocalizationGain n ≤ jetWordOrder a := by
  by_cases h2 : n = 2
  · subst n
    have hm : 2 ≤ jetWordOrder a := by
      by_contra h
      exact hx (hK.2.1 a (by omega) x)
    simpa [shortMemoryLocalizationGain] using hm
  by_cases h4 : n = 4
  · subst n
    have hm : 1 ≤ jetWordOrder a := by
      by_contra h
      exact hx (hK.2.2 a (by omega) x)
    simpa [shortMemoryLocalizationGain] using hm
  simp [shortMemoryLocalizationGain, h2, h4]

/-- The degree-uniform `15/16` reserve applies to the actual derivative
labels of every nonzero irrelevant sector. -/
theorem JetKernel.IsIrrelevant.exponent_reserve {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) {n : ℕ} {a : Fin n → JetLeg}
    {x : Fin n → ℤ × ℤ} (hx : K.value n a x ≠ 0)
    {loss : ℝ} (hloss : loss ≤ 1 / 96) :
    15 / 16 ≤ (n : ℝ) / 2 + jetWordOrder a - 2 - loss * n := by
  have hsupport : 2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1) := by
    by_contra h
    exact hx (K.support n a h x)
  have h := shortMemory_degree_uniform_reserve n hsupport.2.1 hsupport.1 hloss
  have hm : (shortMemoryLocalizationGain n : ℝ) ≤ jetWordOrder a :=
    Nat.cast_le.mpr (hK.wordOrder_ge hx)
  linarith

/-- A rational carry reserve uniform over all even degrees. This uses
only the lower modulus bound `95/96` on the normalization ratio. -/
theorem jetCarry_scalar_reserve (n m : ℕ) (hn : Even n) (hn2 : 2 ≤ n)
    (hm : shortMemoryLocalizationGain n ≤ m) :
    4 * (1 / 2 : ℝ) ^ m * (48 / 95 : ℝ) ^ (n / 2) ≤ 13 / 25 := by
  have hp : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  by_cases h2 : n = 2
  · subst n
    have hm2 : 2 ≤ m := by simpa [shortMemoryLocalizationGain] using hm
    have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hm2
    norm_num at hh ⊢
    linarith
  by_cases h4 : n = 4
  · subst n
    have hm1 : 1 ≤ m := by simpa [shortMemoryLocalizationGain] using hm
    have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hm1
    norm_num at hh ⊢
    linarith
  have hn6 : 6 ≤ n := by obtain ⟨k, hk⟩ := hn; omega
  have hh := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := m)
  have ha := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 48 / 95)
    (by norm_num : (48 / 95 : ℝ) ≤ 1) (show 3 ≤ n / 2 by omega)
  have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4))
    ha (by positivity : (0 : ℝ) ≤ (48 / 95 : ℝ) ^ (n / 2)) (by norm_num : (0 : ℝ) ≤ 4 * 1)
  norm_num at hbound
  linarith

/-- The rational reserve is stronger than `2⁻¹⁵⁄¹⁶`. -/
theorem jetCarry_reserve_le_rpow : (13 / 25 : ℝ) ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := by
  have hp : ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ^ (16 : ℕ) = (2 : ℝ) ^ (-15 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpow : (13 / 25 : ℝ) ^ (16 : ℕ) ≤
      ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ^ (16 : ℕ) := by
    rw [hp]
    norm_num
  exact (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 25)
    (Real.rpow_nonneg (by norm_num) _) (by norm_num : (16 : ℕ) ≠ 0)).mp hpow

/-- Near-unit normalization has a uniform inverse-modulus bound. -/
theorem jetCarry_inverse_norm_le (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
    ‖ζ⁻¹‖ ≤ (96 / 95 : ℝ) := by
  have hrev := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hrev
  have hz : (95 / 96 : ℝ) ≤ ‖ζ‖ := by linarith
  rw [norm_inv]
  calc
    ‖ζ‖⁻¹ ≤ (95 / 96 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hz
    _ = _ := by norm_num

/-- Exact scale algebra for even degrees; no constants are introduced. -/
theorem jetCarry_scale_identity (s : ℝ) (hs : 0 < s) (t m : ℕ) :
    (s / 2) ^ ((t : ℝ) - 2) * (96 / 95 : ℝ) ^ t * (1 / 2 : ℝ) ^ m =
      (4 * (1 / 2 : ℝ) ^ m * (48 / 95 : ℝ) ^ t) * s ^ ((t : ℝ) - 2) := by
  rw [show s / 2 = (1 / 2 : ℝ) * s by ring,
    Real.mul_rpow (by norm_num) hs.le,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_natCast]
  norm_num
  have hp : (1 / 2 : ℝ) ^ t * (96 / 95 : ℝ) ^ t = (48 / 95 : ℝ) ^ t := by
    rw [← mul_pow]
    norm_num
  nlinarith [show (1 / 2 : ℝ) ^ t * (96 / 95 : ℝ) ^ t *
      ((1 / 2 : ℝ) ^ m * s ^ ((t : ℝ) - 2)) =
      (48 / 95 : ℝ) ^ t * ((1 / 2 : ℝ) ^ m * s ^ ((t : ℝ) - 2)) from
        congrArg (fun v => v * ((1 / 2 : ℝ) ^ m * s ^ ((t : ℝ) - 2))) hp]

/-- Scalar carry estimate at any nonzero irrelevant sector. -/
theorem jetCarry_dimensional_factor (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (s : ℝ) (hs : 0 < s) (n m : ℕ) (hn : Even n) (hn2 : 2 ≤ n)
    (hm : shortMemoryLocalizationGain n ≤ m) :
    (s / 2) ^ ((n : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (n / 2)‖ * (1 / 2 : ℝ) ^ m ≤
      (13 / 25 : ℝ) * s ^ ((n : ℝ) / 2 - 2) := by
  have hnorm : ‖ζ⁻¹ ^ (n / 2)‖ ≤ (96 / 95 : ℝ) ^ (n / 2) := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (jetCarry_inverse_norm_le ζ hζ) _
  have heven : (n : ℝ) / 2 = (n / 2 : ℕ) := by
    obtain ⟨k, rfl⟩ := hn
    rw [show (k + k) / 2 = k by omega]
    push_cast
    ring
  calc
    _ ≤ (s / 2) ^ ((n : ℝ) / 2 - 2) * (96 / 95 : ℝ) ^ (n / 2) * (1 / 2 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg (by positivity) _)) (by positivity)
    _ = (4 * (1 / 2 : ℝ) ^ m * (48 / 95 : ℝ) ^ (n / 2)) *
        s ^ ((n : ℝ) / 2 - 2) := by
      rw [heven]
      exact jetCarry_scale_identity s hs (n / 2) m
    _ ≤ _ := mul_le_mul_of_nonneg_right (jetCarry_scalar_reserve n m hn hn2 hm)
      (Real.rpow_nonneg hs.le _)

/-- Assembly of the constant-one carry from its scalar sector factors.
This is a norm transport helper, with its scalar input named explicitly. -/
theorem JetKernel.normAt_normalize_halve_le_of_factors
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (ζ : ℂ)
    (κ ρ s c : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hfactors : ∀ (n : ℕ) (a : Fin (n + 2) → JetLeg),
      (∃ x, K.value (n + 2) a x ≠ 0) →
      ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        (ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 2) / 2)‖) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ jetWordOrder a)) ≤
      ENNReal.ofReal c * ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2))) :
    (K.normalize ζ).normAt κ ρ (s / 2) ≤ ENNReal.ofReal c * K.normAt κ ρ s := by
  unfold normAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  unfold degreeNorm
  simp only [← mul_assoc]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases hzero : ∀ x, K.value (n + 2) a x = 0
  · have hz : (K.normalize ζ).sectorNorm κ (s / 2) (n + 1) a = 0 := by
      rw [(K.normalize ζ).sectorNorm_eq_at κ (s / 2) (n + 1) a 0]
      simp [normalize, hzero]
    simp [hz]
  · have hex : ∃ x, K.value (n + 2) a x ≠ 0 := not_forall.mp hzero
    have hb := K.normalize_sectorNorm_halve_le ζ κ s hκ hs (n + 1) a
    have hc := hfactors n a hex
    calc
      _ ≤ (ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 2) : ENNReal)⁻¹) *
          ((ENNReal.ofReal (‖ζ⁻¹ ^ ((n + 2) / 2)‖) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ jetWordOrder a)) * K.sectorNorm κ s (n + 1) a) :=
        mul_le_mul_right hb _
      _ ≤ _ := by
        have hh := mul_le_mul_left (mul_le_mul_left hc
          (Nat.factorial (n + 2) : ENNReal)⁻¹) (K.sectorNorm κ s (n + 1) a)
        simpa only [Nat.cast_add, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using hh

/-- The complete norm of an irrelevant carry contracts with
constant one before its dimensional and normalization factors are combined. -/
theorem JetKernel.IsIrrelevant.carry_bound {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    (K.normalize ζ).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * K.normAt κ ρ s := by
  have hb : (K.normalize ζ).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal (13 / 25 : ℝ) * K.normAt κ ρ s := by
    apply K.normAt_normalize_halve_le_of_factors ζ κ ρ s (13 / 25) hκ hs.le
    intro n a ⟨x, hx⟩
    have hsupport : 2 ≤ n + 2 ∧ Even (n + 2) ∧
        InfraredBalancedLabels (fun i => (a i).1) := by
      by_contra h
      exact hx (K.support (n + 2) a h x)
    have hh := mul_le_mul_of_nonneg_left
      (jetCarry_dimensional_factor ζ hζ s hs (n + 2) (jetWordOrder a)
        hsupport.2.1 hsupport.1 (hK.wordOrder_ge hx)) (pow_nonneg hρ (n + 2))
    rw [← ENNReal.ofReal_mul (norm_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hρ _) (Real.rpow_nonneg (by positivity) _)),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 13 / 25)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_add, Nat.cast_ofNat, mul_assoc, mul_comm, mul_left_comm] using hh
  exact hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal jetCarry_reserve_le_rpow) _)

/-- Fixed exponent convention of `sec:critical-flow#tree-exponents`. This declaration records the choices; it does not assert
the determinant-tree estimate that uses them. -/
theorem conditionalBulkComparison_treeExponents :
    shortMemoryExponent = 3 / 4 ∧ recursionDerivativeExponent = 7 / 8 ∧
      0 < shortMemoryExponent ∧ shortMemoryExponent < recursionDerivativeExponent ∧
      recursionDerivativeExponent < 1 := by
  norm_num [shortMemoryExponent, recursionDerivativeExponent]

end TiltedIsing.Impl.RG
