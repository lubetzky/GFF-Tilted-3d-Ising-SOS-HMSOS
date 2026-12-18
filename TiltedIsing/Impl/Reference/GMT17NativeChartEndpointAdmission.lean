-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointNorm
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpointNorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Small-coupling admission of the native endpoint

A factor of the bare activity is kept outside the summable geometric
majorant for the valences. The source factorial leaves one linear
factor in the valence, and the diameter contributes two more powers.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped ENNReal

private noncomputable def chartEndpointReserve (ε s κ : ℝ) : ℝ :=
  4 * (ε⁻¹ * Real.sqrt s) * Real.exp (2 * κ * Real.sqrt (4 * s))

private theorem chartPhysicalBare_degree_scaled_le (a : ℝ) (k : ℕ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) :
    let n := 2 * (k + 1)
    let W := chartPhysicalBare a
    let R := chartEndpointReserve ε.val s.val κ.val
    ENNReal.ofReal (ε.val ^ (-(n : ℝ)) * s.val ^ ((n : ℝ) / 2 - 2) /
        (Nat.factorial (n - 1) : ℝ)) *
      (⨆ root : Position, ∑' γ : Fin n → Fin 4, ∑' x : Fin n → Position,
        if x 0 = root then ENNReal.ofReal
          (‖W.kernel n γ x‖ * (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
            Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x)) else 0) ≤
      ENNReal.ofReal (8 * (1 + 2 * s.val) ^ 2 / s.val ^ 2 *
        (n : ℝ) * ((k : ℝ) + 2) ^ 2 * R ^ n * (|bareCoordinate a| / 32) ^ k) := by
  let n := 2 * (k + 1)
  let R := chartEndpointReserve ε.val s.val κ.val
  let c := ε.val ^ (-(n : ℝ)) * s.val ^ ((n : ℝ) / 2 - 2) /
        (Nat.factorial (n - 1) : ℝ)
  let E := Real.exp (2 * κ.val * Real.sqrt (4 * s.val))
  have hc : 0 ≤ c :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.rpow_nonneg s.property.le _))
      (by positivity)
  have hn : 0 < n := by dsimp [n]; omega
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have he : n - 1 + 1 = n := by omega
    calc
      (n.factorial : ℝ) = ((n - 1 + 1).factorial : ℝ) := by rw [he]
      _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, he]
  have hrpow :
      ε.val ^ (-(n : ℝ)) * s.val ^ ((n : ℝ) / 2 - 2) * E ^ n * (4 : ℝ) ^ n =
        R ^ n / s.val ^ 2 := by
    have h2 : s.val ^ (2 : ℝ) = s.val ^ (2 : ℕ) := Real.rpow_natCast s.val 2
    have hhalf : s.val ^ ((n : ℝ) / 2) = Real.sqrt s.val ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul s.property.le]
      congr 1
      ring
    rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast, Real.rpow_sub s.property,
      h2, hhalf, ← inv_pow]
    dsimp only [R, chartEndpointReserve, E]
    simp only [mul_pow]
    ring
  dsimp only
  have hM := iSup_le fun root => chartPhysicalBare_rooted_sum_le a k s.val κ.val
    s.property.le κ.property.le root
  change ENNReal.ofReal c * _ ≤ _
  refine (mul_le_mul le_rfl hM bot_le bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  change c * (4 * ((n.factorial : ℝ) * (1 + 2 * s.val) ^ 2 * ((k : ℝ) + 2) ^ 2 *
    E ^ n) * (2 * (|bareCoordinate a| / 32) ^ k * (4 : ℝ) ^ n)) = _
  rw [hfac]
  have hnf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  calc
    _ = (8 * (1 + 2 * s.val) ^ 2 * (n : ℝ) * ((k : ℝ) + 2) ^ 2 *
        (|bareCoordinate a| / 32) ^ k) *
        (ε.val ^ (-(n : ℝ)) * s.val ^ ((n : ℝ) / 2 - 2) * E ^ n * (4 : ℝ) ^ n) := by
      dsimp only [c]
      field_simp [hnf] <;> ring
    _ = _ := by rw [hrpow]; ring

/-- For fixed degree parameter, scale and spatial weight, the exact
source endpoint norm of the GMT17 bare contours is linear in the bare
activity on a positive interval. The spatial weight can in particular
be chosen to be `sqrt 2 * κ` for the common sine-chart estimate. -/
theorem chartPhysicalBare_endpointNorm_le (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a : ℝ, |bareCoordinate a| / 32 ≤ r →
      conditionalRGInfraredEndpointNorm ε s κ (chartPhysicalBare a).kernel ≤
        ENNReal.ofReal (C * (|bareCoordinate a| / 32)) := by
  classical
  let R := chartEndpointReserve ε.val s.val κ.val
  have hR : 0 < R := mul_pos (mul_pos (by norm_num)
    (mul_pos (inv_pos.mpr ε.property.1) (Real.sqrt_pos.2 s.property))) (Real.exp_pos _)
  let r := (2 * R ^ 2)⁻¹
  let K := 16 * (1 + 2 * s.val) ^ 2 / s.val ^ 2 * R ^ 4
  let M (j : ℕ) := K * ((j : ℝ) + 3) ^ 3 * (1 / 2 : ℝ) ^ j
  have hK : 0 < K := by
    have h := s.property
    dsimp [K]
    positivity
  have hM₀ (j : ℕ) : 0 ≤ M j := by dsimp [M]; positivity
  have hM : Summable M := by
    have hg := summable_pow_mul_geometric_of_norm_lt_one 3
      (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
    have hshift := (summable_nat_add_iff 3).2 hg
    refine (hshift.mul_left (8 * K)).congr fun j => ?_
    simp only [M, Nat.cast_add, Nat.cast_ofNat, pow_add]
    ring
  refine ⟨r, ∑' j, M j, by dsimp [r]; positivity,
    hM.tsum_pos hM₀ 0 (by dsimp [M]; positivity), ?_⟩
  intro a ha
  let b := |bareCoordinate a| / 32
  have hb : 0 ≤ b := by positivity
  have hbase : b * R ^ 2 ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg R)
    have hr : r * R ^ 2 = 1 / 2 := by
      dsimp only [r]
      field_simp [hR.ne']
    exact hm.trans_eq hr
  -- Reindex the positive even degrees, retaining the zero quadratic.
  unfold conditionalRGInfraredEndpointNorm
  let F (n : ℕ) :=
    if hn : 2 ≤ n ∧ Even n then
      ENNReal.ofReal (ε.val ^ (-(n : ℝ)) * s.val ^ ((n : ℝ) / 2 - 2) /
        (Nat.factorial (n - 1) : ℝ)) *
        ⨆ root : Position, ∑' γ : Fin n → Fin 4, ∑' x : Fin n → Position,
          if x ⟨0, by omega⟩ = root then
            ENNReal.ofReal (‖(chartPhysicalBare a).kernel n γ x‖ *
              (1 + s.val * conditionalRGTupleDiameter x) ^ 2 *
              Real.exp (2 * κ.val * conditionalRGPositionTreeLength s.val x))
          else 0
    else 0
  change (∑' n, F n) ≤ _
  have hne (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => 2 * (k + 1))) : F n = 0 := by
    by_cases h : 2 ≤ n ∧ Even n
    · exact (hn ⟨n / 2 - 1, chartDegree n h⟩).elim
    · exact dite_eq_right h
  let d (k : ℕ) := 2 * (k + 1)
  have hi : Function.Injective d := by intro i j hij; dsimp [d] at hij; omega
  have hRng : Function.support F ⊆ Set.range d := by
    intro n hn
    by_contra hc
    exact hn (hne n hc)
  let e := Equiv.ofInjective d hi
  have hindex : (∑' n, F n) = ∑' k, F (d k) :=
    (tsum_subtype_eq_of_support_subset hRng).symm.trans (e.tsum_eq _).symm
  rw [hindex]
  have hzero : F 2 = 0 := by
    have hz (γ : Fin 2 → Fin 4) (x : Fin 2 → Position) :
        (chartPhysicalBare a).kernel 2 γ x = 0 := by
      rw [← RenormalizedQuasiparticleInteraction.toJetKernel_zeroJets _ _ (by omega),
        chartPhysicalBare_toJetKernel, chartCellBare_value a 0]
      simp [chartBareGeometry]
    simp [F, hz]
  rw [tsum_eq_zero_add' ENNReal.summable]
  change F 2 + _ ≤ _
  rw [hzero, zero_add]
  calc
    _ ≤ ∑' j, ENNReal.ofReal (M j * b) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hn : 2 ≤ 2 * (j + 1 + 1) ∧ Even (2 * (j + 1 + 1)) :=
        ⟨by omega, even_two_mul _⟩
      have hscaled := chartPhysicalBare_degree_scaled_le a (j + 1) ε s κ
      have hscaled' :
          F (2 * (j + 1 + 1)) ≤ ENNReal.ofReal
            (8 * (1 + 2 * s.val) ^ 2 / s.val ^ 2 * ((2 * (j + 1 + 1) : ℕ) : ℝ) *
              (((j + 1 : ℕ) : ℝ) + 2) ^ 2 * R ^ (2 * (j + 1 + 1)) * b ^ (j + 1)) := by
        dsimp only [F]
        rw [dite_eq_left hn]
        convert hscaled using 3
        funext root
        apply tsum_congr
        intro γ
        apply tsum_congr
        intro x
        have hz : (⟨0, by omega⟩ : Fin (2 * (j + 1 + 1))) = 0 := Fin.ext rfl
        rw [hz]
      refine hscaled'.trans ?_
      apply ENNReal.ofReal_le_ofReal
      change 8 * (1 + 2 * s.val) ^ 2 / s.val ^ 2 *
          ((2 * (j + 1 + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2) ^ 2 *
            R ^ (2 * (j + 1 + 1)) * b ^ (j + 1) ≤ _
      have hnval : ((2 * (j + 1 + 1) : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 3) := by push_cast; linarith
      have hp := pow_le_pow_left₀ (mul_nonneg hb (sq_nonneg R)) hbase j
      have hform :
          8 * (1 + 2 * s.val) ^ 2 / s.val ^ 2 *
            ((2 * (j + 1 + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2) ^ 2 *
              R ^ (2 * (j + 1 + 1)) * b ^ (j + 1) =
          (K / 2) * ((2 * (j + 1 + 1) : ℕ) : ℝ) * ((j : ℝ) + 3) ^ 2 *
            (b * R ^ 2) ^ j * b := by
        rw [pow_mul R, pow_succ (R ^ 2), pow_succ (R ^ 2), pow_succ b, mul_pow]
        dsimp only [K]
        push_cast
        ring
      rw [hform]
      calc
        _ ≤ (K / 2) * (2 * ((j : ℝ) + 3)) * ((j : ℝ) + 3) ^ 2 *
              (1 / 2 : ℝ) ^ j * b := by gcongr
        _ = M j * b := by dsimp [M]; ring
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hM₀ j) hb) (hM.mul_right b),
        hM.tsum_mul_right]

/-- The admission bound at the common sine chart's spatial rate, on
an interval in the paper's plaquette parameter. -/
theorem chartPhysicalBare_admitted (ε : ConditionalRGDegreeParameter)
    (s : {x : ℝ // 0 < x}) (κ : ℝ) (hκ : 0 < κ) :
    let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * κ, by positivity⟩
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a : ℝ, |a| < r →
      0 ≤ C * |a| ∧ C * |a| ≤ ε.val ∧
      conditionalRGInfraredEndpointNorm ε s θ (chartPhysicalBare a).kernel ≤
        ENNReal.ofReal (C * |a|) := by
  intro θ
  obtain ⟨r, C, hr, hC, hbound⟩ := chartPhysicalBare_endpointNorm_le ε s θ
  let R := min 1 (min (r / 2) (ε.val / (2 * C)))
  refine ⟨R, 2 * C, ?_, by positivity, fun a ha => ?_⟩
  · dsimp only [R]
    exact lt_min zero_lt_one (lt_min (by positivity)
      (div_pos ε.property.1 (by positivity)))
  have ha₁ : |a| ≤ 1 := ha.le.trans (min_le_left _ _)
  have ha₂ : |a| ≤ r / 2 := ha.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₃ : |a| ≤ ε.val / (2 * C) :=
    ha.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcoord : |bareCoordinate a| / 32 = |Real.exp a - 1| := by
    rw [bareCoordinate, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
    ring
  have hact : |bareCoordinate a| / 32 ≤ 2 * |a| :=
    hcoord.symm ▸ Real.abs_exp_sub_one_le ha₁
  have ha₄ : |bareCoordinate a| / 32 ≤ r := hact.trans (by linarith)
  refine ⟨by positivity, ?_, (hbound a ha₄).trans ?_⟩
  · linarith [(le_div_iff₀ (show 0 < 2 * C by positivity)).mp ha₃]
  · apply ENNReal.ofReal_le_ofReal
    linarith [mul_le_mul_of_nonneg_left hact hC.le]

end TiltedIsing.Impl.Reference.GMT17Native
