-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootOrderInfimum
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootUnary
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrders
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! # A scalar connected-order envelope at a prescribed ratio -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem diagonalCumulantPath_eq_taylor
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (X Y : PreparedCoords w) (r : ℕ) (z : ℂ) :
    let p (s : ℂ) := stagedCumulantTestWithCovariance w C ∅ r (fun _ => X + s • Y)
    p z = ∑ k ∈ Finset.range (r + 1), z ^ k * ((k.factorial : ℂ)⁻¹ * iteratedDeriv k p 0) := by
  classical
  intro p
  have hmaps : ∀ S : Finset (Fin r), S ∈ Finset.univ → S.card ∈ Finset.range (r + 1) := by
    intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  dsimp only [p]
  rw [stagedMultilinearPath_expand]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [stagedMultilinearTest_iteratedDeriv_path, ← mul_assoc ((k.factorial : ℂ)⁻¹),
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_filter.mp hS).2]

/-- For a small ordinary input, a positive derivative of the scalar
connected order is bounded by its marked binomial price uniformly at
the prescribed ratio. The all-ordinary order is absent from this bound. -/
theorem stagedRootOrder_deriv_le_of_cap_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      ‖ζ‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
      ∀ H κ t : ℝ, 20 * Real.sqrt stagedWordConst ≤ H →
      16 * Real.sqrt (max 1 (384 / Real.pi ^ 2)) ≤ H → 0 ≤ κ → 0 ≤ t →
      ∀ X Y : PreparedCoords w, X ∈ PreparedTame w → Y ∈ PreparedTame w →
        stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      ∀ k p : ℕ, 0 < k →
      ‖iteratedDeriv k (fun z : ℂ =>
        stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) ∅ (k+p)
          (fun _ => X + z • Y)) 0‖ ≤
        ((k.factorial : ℝ) * (stagedSeminormOf w H j Y)^k) *
          ((p+k).choose k * (A*t)^p) := by
  obtain ⟨A, hA, hOrder⟩ := stagedRootOrder_scalar_le_of_ordinaryCap_atPrescribedRatio P
  refine ⟨A, hA, ?_⟩
  intro i ζ j L hL N w hζ hSide H κ t hH hH' hκ ht X Y hX hY hCap k p hk
  rw [stagedCumulantTestWithCovariance_iteratedDeriv_path_pack w _ ∅ X Y hX hY]
  by_cases h : 2 ≤ k + p
  · exact hOrder i ζ j L hL N hζ hSide H κ t hH' hκ ht X Y hY hCap k p hk h
  · obtain rfl : k = 1 := by omega
    obtain rfl : p = 0 := by omega
    have hAppend : Fin.append (fun _ : Fin 1 => Y) (fun _ : Fin 0 => X) = fun _ => Y := by
      funext a
      exact Fin.addCases (fun i => Fin.append_left ..) (fun i => Fin.elim0 i) a
    simpa only [hAppend, Nat.add_zero, Nat.zero_add, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, pow_one, pow_zero, Nat.choose_self, mul_one] using
      stagedCumulantTest_one_scalar_le_seminorm_of_prescribedRatio w ζ j H hH hζ Y hY

/-- A scalar order envelope on a direction disc follows from a bound on
the positive Taylor coefficients and the vacuum series at the center.
The geometric majorant also bounds the whole connected sum on the disc. -/
theorem stagedRootOrder_scalar_normalEnvelope
    (w : Window) (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ)
    (X Y : PreparedCoords w) {a b : ℝ} (ha : 0 ≤ a) (haSmall : a ≤ 1 / 4) (hb : 0 ≤ b) :
    let p (r : ℕ) (z : ℂ) := stagedCumulantTestWithCovariance w C ∅ r (fun _ => X + z • Y)
    (∀ k l : ℕ, 0 < k → ‖iteratedDeriv k (p (k+l)) 0‖ ≤
      ((k.factorial : ℝ) * b^k) * ((k+l).choose k * a^l)) →
    ∀ r (z : ℂ), ‖z‖ * b ≤ 1 / 4 → ‖p r z‖ ≤ ‖p r 0‖ + (1 / 2 : ℝ)^r := by
  classical
  intro p hPrice r z hz
  have hTaylor := diagonalCumulantPath_eq_taylor w C X Y r z
  dsimp only at hTaylor
  change p r z = _ at hTaylor
  rw [hTaylor, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ?_
  have hEach (k : ℕ) (hk : k ∈ Finset.range r) :
      ‖z ^ (k + 1) * (((k + 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (k + 1) (p r) 0)‖ ≤
      (r.choose (k + 1) : ℝ) * (1 / 4 : ℝ)^r := by
    let l := r - (k + 1)
    have hr : k + 1 + l = r := Nat.add_sub_of_le (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have h := hPrice (k + 1) l (Nat.succ_pos k)
    rw [hr] at h
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans ?_
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    calc
      _ = (r.choose (k + 1) : ℝ) * ((‖z‖ * b)^(k+1) * a^l) := by
        rw [mul_pow]
        field_simp
      _ ≤ _ := by
        rw [show (1 / 4 : ℝ)^r = (1 / 4 : ℝ)^(k+1) * (1 / 4 : ℝ)^l by
          rw [← pow_add, hr]]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hz _) (pow_le_pow_left₀ ha haSmall _)
            (by positivity) (by positivity)) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hEach).trans ?_
  rw [← Finset.sum_mul]
  have hChoose : (∑ k ∈ Finset.range r, (r.choose (k+1) : ℝ)) ≤ 2^r := by
    have he : (∑ k ∈ Finset.range (r+1), (r.choose k : ℝ)) = 2^r := by
      exact_mod_cast Nat.sum_range_choose r
    rw [Finset.sum_range_succ'] at he
    linarith [Nat.cast_nonneg (α := ℝ) (r.choose 0)]
  calc
    _ ≤ 2^r * (1 / 4 : ℝ)^r := mul_le_mul_of_nonneg_right hChoose (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
