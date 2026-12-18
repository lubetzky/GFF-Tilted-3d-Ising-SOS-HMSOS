-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningOutgoingMajorant
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # The initial engineering budget on a finite source disc -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal NNReal

private theorem initialMarkedChildBudget_div_factorial
    (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ) (B : ℝ≥0∞) (f m : ℕ) :
    sourceRGInitialMarkedChildBudget c σ B f m / (f.factorial : ℝ) =
      4 * B.toReal * (2 / min 1 c.val) ^ f * ((σ : ℝ)⁻¹) ^ m := by
  have hc : 0 < min 1 c.val := lt_min one_pos c.property
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  unfold sourceRGInitialMarkedChildBudget
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [mul_inv, inv_pow, div_eq_mul_inv]
  have hc' : (min 1 c.val)⁻¹ ^ f * min 1 c.val ^ f = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
  have hf : (f.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  calc
    _ = B.toReal * 2 ^ f := by ring
    _ = (1 : ℝ) * (B.toReal * 2 ^ f) := (one_mul _).symm
    _ = ((min 1 c.val)⁻¹ ^ f * min 1 c.val ^ f) * (B.toReal * 2 ^ f) :=
      congrArg (· * (B.toReal * 2 ^ f)) hc'.symm
    _ = _ := by ring

private theorem initialOutgoingEngineering_eq (f : ℕ) {ρ s : ℝ} (hs : 0 < s) :
    (s ^ 2)⁻¹ * ρ ^ f * (Real.sqrt s) ^ f = ρ ^ f * s ^ ((f : ℝ) / 2 - 2) := by
  have hpow : (Real.sqrt s) ^ f = s ^ ((f : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (s ^ (1 / (2 : ℝ))) ^ (f : ℝ) := (Real.rpow_natCast _ _).symm
      _ = s ^ ((1 / (2 : ℝ)) * f) := (Real.rpow_mul hs.le _ _).symm
      _ = _ := by congr 1; ring
  rw [hpow, Real.rpow_sub hs, div_eq_mul_inv, Real.rpow_two]
  ring

/-- On a support of cardinality `N`, the initial dimensionless child
mass is summable jointly in incoming degree and Taylor order. The
ordinary order-zero contribution is exactly its input norm. The
positive orders have a geometric mass with an explicit factor (NR/σ)
and hence can be made small by reducing the support-indexed radius.
The marked summand here is the shell-zero rooted bound with the field
factorial already cancelled (the proof of Lemma 5.32 [`lem:marked-source-comparison`]; the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem sourceRGInitialOutgoingMajorant_of_markedBudget
    {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hU : U.FiniteAt κ ρ s) (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (B : ℝ≥0∞) (N : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hd : 2 * ρ * Real.sqrt s / min 1 c.val < 1) (hr : (N : ℝ) * R / σ < 1) :
    let b := 2 * ρ * Real.sqrt s / min 1 c.val
    let t := (N : ℝ) * R / σ
    let A (d m : ℕ) := (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
      (if m = 0 then (U.degreeNorm κ s d).toReal
       else sourceRGInitialMarkedChildBudget c σ B (d + 2) m / ((d + 2).factorial : ℝ)) *
      ((N : ℝ) * R) ^ m
    (∀ d m, 0 ≤ A d m) ∧ (Summable fun a : ℕ × ℕ => A a.1 a.2) ∧
      (∑' d, ∑' m, A d m) =
        (U.normAt κ ρ s).toReal + (4 * B.toReal * (s ^ 2)⁻¹) *
          (b ^ 2 * (1 - b)⁻¹) * (t * (1 - t)⁻¹) := by
  intro b t A
  have hc : 0 < min 1 c.val := lt_min one_pos c.property
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  let C := 4 * B.toReal * (s ^ 2)⁻¹
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let O (d : ℕ) := U.oneStepInputDegreeMass κ ρ s (d + 2)
  have hO (d) : 0 ≤ O d := U.oneStepInputDegreeMass_nonneg κ ρ s _
  have hsumO : Summable O := (summable_nat_add_iff 2).mpr hU.oneStepInputDegreeMass_summable
  have hzero (d : ℕ) : A d 0 = O d := by
    simp only [A, pow_zero, mul_one, O, JetKernel.oneStepInputDegreeMass_add_two]
    rw [initialOutgoingEngineering_eq _ hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    norm_cast
  have hsucc (d m : ℕ) : A d (m + 1) = C * b ^ (d + 2) * t ^ (m + 1) := by
    dsimp only [A, b, t, C]
    rw [ite_eq_right (Nat.succ_ne_zero m), initialMarkedChildBudget_div_factorial c σ hσ B]
    simp only [div_eq_mul_inv, mul_pow]
    ring
  have hA (d m : ℕ) : 0 ≤ A d m := by
    cases m with
    | zero => rw [hzero]; exact hO d
    | succ m => rw [hsucc]; positivity
  have hT := summable_geometric_of_lt_one ht hr
  have hD := summable_geometric_of_lt_one hb hd
  have hTail (d : ℕ) : Summable (fun m : ℕ => A d (m + 1)) := by
    simpa only [hsucc, pow_succ t, mul_assoc] using (hT.mul_right t).mul_left (C * b ^ (d + 2))
  have hrow (d) : Summable (A d) := (summable_nat_add_iff 1).mp (hTail d)
  have hOrder (d) : (∑' m, A d m) = O d + (C * (t * (1 - t)⁻¹)) * b ^ (d + 2) := by
    rw [← (hrow d).sum_add_tsum_nat_add 1, Finset.sum_range_one, hzero]
    simp_rw [hsucc, pow_succ t]
    rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one ht hr]
    ring
  have hD' : Summable (fun d : ℕ => b ^ (d + 2)) := (summable_nat_add_iff 2).mpr hD
  have hSeries : Summable (fun d => ∑' m, A d m) := by
    simp_rw [hOrder]
    exact hsumO.add (hD'.mul_left _)
  refine ⟨hA, (summable_prod_of_nonneg (fun a : ℕ × ℕ => hA a.1 a.2)).mpr ⟨hrow, hSeries⟩, ?_⟩
  have hOrdinary : (∑' d, O d) = (U.normAt κ ρ s).toReal := by
    rw [← hU.tsum_oneStepInputDegreeMass]
    have h := hU.oneStepInputDegreeMass_summable.sum_add_tsum_nat_add 2
    have hSmall : ∑ d ∈ Finset.range 2, U.oneStepInputDegreeMass κ ρ s d = 0 := by
      refine Finset.sum_eq_zero fun d hd' => ?_
      simp [JetKernel.oneStepInputDegreeMass, show ¬ 2 ≤ d from not_le.mpr (Finset.mem_range.mp hd')]
    rw [hSmall, zero_add] at h
    exact h
  simp_rw [hOrder]
  rw [hsumO.tsum_add (hD'.mul_left _), hOrdinary, tsum_mul_left]
  simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hb hd]
  ring

/-- The radius for the two counted shell-zero majorants can be selected
from a common bound on the initial marked norm and the ordinary
smallness threshold. Only the cardinality of the fixed source support
enters its selection (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem sourceRGInitialOutgoingCountedMajorants_of_budgets
    {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ)
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (N : ℕ)
    (hd : 2 * ρ * Real.sqrt s / min 1 c.val < 1)
    {ratio : ℝ} (hratio : 0 ≤ ratio) :
    ∃ R : ℝ, 0 < R ∧ R ≤ σ ∧
      ∀ {a τ : ℝ}, 0 ≤ a → 0 ≤ τ → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
      ∀ {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) (B : ℝ≥0∞) (_ : B ≤ Bmax),
        U.FiniteAt κ ρ s → ratio * (U.normAt κ ρ s).toReal ≤ 1 / 4 →
        let A (d m : ℕ) := (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
          (if m = 0 then (U.degreeNorm κ s d).toReal
           else sourceRGInitialMarkedChildBudget c σ B (d + 2) m / ((d + 2).factorial : ℝ)) *
          ((N : ℝ) * R) ^ m
        (Summable fun u : ℕ × ℕ => jetKernelOneStepCountedSelf u.1 a τ * A u.1 u.2) ∧
        (Summable fun u : Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ =>
          jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ ratio *
            ∑ p ∈ (Finset.univ : Finset (Fin (u.1 + 2))).piAntidiag u.2.2,
              ∏ i, A (u.2.1 i) (p i)) := by
  let b := 2 * ρ * Real.sqrt s / min 1 c.val
  have hb : b < 1 := hd
  have hσ' : (0 : ℝ) < σ := by exact_mod_cast hσ
  let D := 4 * (s ^ 2)⁻¹ * (b ^ 2 * (1 - b)⁻¹)
  have hD : 0 ≤ D := by dsimp only [D]; positivity [sub_pos.mpr hb]
  let M := ratio * D * Bmax.toReal
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hratio hD) ENNReal.toReal_nonneg
  let R := (σ : ℝ) / (2 * ((N : ℝ) + 1) * (1 + M))
  have hR : 0 < R := by dsimp only [R]; positivity
  have hden : 0 < 2 * ((N : ℝ) + 1) * (1 + M) := by positivity
  have hRσ : R ≤ (σ : ℝ) := by
    apply div_le_self hσ'.le
    have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
    nlinarith only [hM, hN, mul_nonneg hN hM]
  let t := (N : ℝ) * R / (σ : ℝ)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht' : t ≤ 1 / (2 * (1 + M)) := by
    have hEq : t = ((N : ℝ) / ((N : ℝ) + 1)) / (2 * (1 + M)) := by
      dsimp only [R, t]
      field_simp
    rw [hEq]
    exact div_le_div_of_nonneg_right (div_le_one_of_le₀ (by linarith) (by positivity)) (by positivity)
  have hhalf : t ≤ 1 / 2 := ht'.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have htm : t * (1 - t)⁻¹ ≤ 2 * t := by
    rw [← div_eq_mul_inv]
    have hv := (div_le_iff₀ (show 0 < 1 - t by linarith)).mpr
      (show t ≤ (2 * t) * (1 - t) by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hhalf)])
    exact hv
  have hMt : M * (2 * t) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 2 * (1 + M) by positivity)).mp ht'
    nlinarith only [h, ht]
  refine ⟨R, hR, hRσ, ?_⟩
  intro a τ ha hτ hSelf hBranch p U B hB hU hsmall A
  obtain ⟨hA, hsum, hEq⟩ := sourceRGInitialOutgoingMajorant_of_markedBudget U hρ hs hU
    c σ hσ B N hR.le hd (show t < 1 by linarith)
  have hCoefficient : ratio * D * B.toReal ≤ M :=
    mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hBmax.ne hB) (mul_nonneg hratio hD)
  have hSmall : ratio * (∑' d, ∑' m, A d m) / 2 < 1 := by
    rw [hEq, mul_add]
    have hterm : ratio * (4 * B.toReal * (s ^ 2)⁻¹ *
        (b ^ 2 * (1 - b)⁻¹) * (t * (1 - t)⁻¹)) ≤ 1 := by
      calc
        _ = (ratio * D * B.toReal) * (t * (1 - t)⁻¹) := by dsimp only [D]; ring
        _ ≤ M * (2 * t) :=
          mul_le_mul hCoefficient htm (by positivity [sub_pos.mpr (show t < 1 by linarith)]) hM
        _ ≤ 1 := hMt
    linarith only [hsmall, hterm]
  exact ⟨sourceRGOutgoing_countedSelf_summable_of_childMajorant A hA hsum ha hτ hSelf,
    sourceRGOutgoing_countedBranching_summable_of_childMajorant A hA hsum ha hτ hratio hBranch hSmall⟩

end TiltedIsing.Impl.RG

end
