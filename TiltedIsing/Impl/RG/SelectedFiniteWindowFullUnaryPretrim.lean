-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget
import Mathlib.Data.Fintype.Powerset

/-! # Pretrim mass of the full one-vertex logarithmic order -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem fullUnary_weight_le {f : ℕ} (β : Fin f → Bool × Bool)
    (a A Γ : ℝ) (ha : 0 ≤ a) (hΓ : 0 ≤ Γ)
    (haA : a ≤ A/2) (hGram : Γ ≤ (A/2)^2) :
    (∑' K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β),
      ENNReal.ofReal (a^K.degree * Γ^K.pairs)) ≤ ENNReal.ofReal (A^f) := by
  classical
  let B := NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β)
  let cut (K : B) := K.slots 0
  have hInj : Function.Injective cut := by
    rintro ⟨S, hS, eS, bS⟩ ⟨S', hS', eS', bS'⟩ h
    have he : S = S' := funext fun i => by
      rw [Fin.eq_zero i]
      exact h
    subst S'
    rfl
  have hA : 0 ≤ A := by linarith
  letI : Fintype B := Fintype.ofInjective cut hInj
  have hCard : Fintype.card B ≤ 2^f := by
    simpa only [Fintype.card_finset, Fintype.card_fin] using Fintype.card_le_of_injective cut hInj
  have hOne (K : B) : ENNReal.ofReal (a^K.degree * Γ^K.pairs) ≤ ENNReal.ofReal ((A/2)^f) := by
    have hF : K.degree + 2*K.pairs = f := by
      have h := Fintype.card_congr K.pick
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
        Finset.card_univ, Nat.zero_add, one_nsmul] at h
      omega
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (A/2)^K.degree * ((A/2)^2)^K.pairs :=
        mul_le_mul (pow_le_pow_left₀ ha haA _) (pow_le_pow_left₀ hΓ hGram _)
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, ← pow_add, hF]
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : B, ENNReal.ofReal ((A/2)^f) := Finset.sum_le_sum (fun K _ => hOne K)
    _ ≤ (2 : ℝ≥0∞)^f * ENNReal.ofReal ((A/2)^f) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hCard) le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, show 2*(A/2) = A by ring]

/-- The full unary cut sum, including the uncontracted cut, has finite
pretrim mass at an output degree weight at most half the incoming
weight. The source allocation can use a dependent indexing of the
single incoming vertex. -/
theorem selectedFiniteWindowFullUnary_pretrimMass_of_allocatedInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      0 ≤ a → a ≤ A/2 → Γ ≤ (A/2)^2 →
      ∀ {f m : ℕ} {src : Fin 1 → ℕ} (hf : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)) (U : ∀ k, VM f (src k))
        (keep : Fin m → Σ k : Fin 1, Fin (src k)), src 0 = m →
      (∀ l, (dirs l).length ≤ 2) →
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂(U 0).variation) < ⊤ →
      let B := NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β)
      let ν (K : B) := K.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
        0 (fun _ => dirs) keep U (fun _ => 1) 1
      nativeJetFamilyMass (fun K : B => K.degree) T κ a R R
        (fun K => K.directions (fun _ => dirs)) ν ≤ nativeJetMass T κ A R R dirs (U 0) := by
  obtain ⟨C,Γ,κ₀,hC,hΓ,hκ₀,hEach⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass P
  refine ⟨Γ,κ₀,hΓ,hκ₀,?_⟩
  intro i g κ a A j L hL N D w R T hκ hc hz hside ha haA hGram f m src hf β dirs U keep hSrc hd hU B ν
  have hR : 0 < R := by dsimp [R]; positivity
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR Fact.out⟩
  let M := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(U 0).variation
  let F := ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let S := ENNReal.ofReal (R^m / R^2)
  have hRow (K : B) : nativeJetMass T κ a R R (K.directions (fun _ => dirs)) (ν K) ≤
      S * (M * F) * ENNReal.ofReal (a^K.degree * Γ^K.pairs) := by
    have h := (hEach i g κ j L hL N hκ hc hz hside K 0 (fun _ => dirs)
      (fun _ => hd) keep U 1 a ha (fun _ => hf) (fun k => by fin_cases k; exact hU)).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.zero_add, one_nsmul, pow_one, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      enorm_one, one_mul, Nat.mul_zero, pow_zero, div_one, Nat.sub_zero] at h
    change _ ≤ (∏ k : Fin 1, ∫⁻ x,
      referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) * _ at h
    rw [Fin.prod_univ_one] at h
    have hCount : (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun l : Fin 1 => f - (K.slots l).card)) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast assignedWickTrees_one_card_le (fun l : Fin 1 => f - (K.slots l).card)
    have hW : S * (ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
        R^(ordinaryJetOrder (K.directions (fun _ => dirs)))) * (∫⁻ x,
          referenceUV_torusSteinerWeight (R*T) κ (fun k => R • x k) ∂(ν K).variation)) =
        nativeJetMass T κ a R R (K.directions (fun _ => dirs)) (ν K) := by
      unfold nativeJetMass
      have hS : 0 ≤ R^m / R^2 := by positivity
      rw [← mul_assoc, ← ENNReal.ofReal_mul hS]
      congr 2
      rw [mul_pow, pow_add]
      ring
    rw [← hW]
    refine (mul_le_mul' le_rfl h).trans ?_
    calc
      _ ≤ S * (M * (F * (1 * ENNReal.ofReal (a^K.degree * Γ^K.pairs)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hCount le_rfl)))
      _ = _ := by simp only [one_mul, mul_assoc]
  unfold nativeJetFamilyMass
  refine (ENNReal.tsum_le_tsum hRow).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (fullUnary_weight_le β a A Γ ha (zero_le_one.trans hΓ) haA hGram)).trans_eq ?_
  have hA : 0 ≤ A := by linarith
  calc
    S * (M * F) * ENNReal.ofReal (A^f) = (S * F * ENNReal.ofReal (A^f)) * M := by ac_rfl
    _ = nativeJetMass T κ A R R dirs (U 0) := by
      unfold nativeJetMass
      congr 1
      dsimp [S,F]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hSrc, pow_add]
      ring

/-- The full unary cut sum, including the uncontracted cut, has finite
pretrim mass at an output degree weight at most half the incoming
weight. This bound is for absolute summation of the raw order. -/
theorem selectedFiniteWindowFullUnary_pretrimMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ a A : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L) (N : ℕ),
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L →
      0 ≤ a → a ≤ A/2 → Γ ≤ (A/2)^2 →
      ∀ {f m : ℕ} (hf : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)) (U : VM f m) (keep : Fin m → Σ _ : Fin 1, Fin m),
      (∀ l, (dirs l).length ≤ 2) →
      (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k) ∂U.variation) < ⊤ →
      let B := NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β)
      let ν (K : B) := K.coefficient (selectedTorusGeometryAtRatio D (zAt w g j) j L)
        0 (fun _ => dirs) keep (fun _ => U) (fun _ => 1) 1
      nativeJetFamilyMass (fun K : B => K.degree) T κ a R R
        (fun K => K.directions (fun _ => dirs)) ν ≤ nativeJetMass T κ A R R dirs U := by
  obtain ⟨Γ,κ₀,hΓ,hκ₀,H⟩ := selectedFiniteWindowFullUnary_pretrimMass_of_allocatedInput P
  refine ⟨Γ,κ₀,hΓ,hκ₀,?_⟩
  intro i g κ a A j L hL N D w R T hκ hκ₀' hz hside ha hReserve hGram
    f m hf β dirs U keep hDirs hU
  exact H i g κ a A j L hL N hκ hκ₀' hz hside ha hReserve hGram
    hf β dirs (fun _ => U) keep rfl hDirs hU

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
