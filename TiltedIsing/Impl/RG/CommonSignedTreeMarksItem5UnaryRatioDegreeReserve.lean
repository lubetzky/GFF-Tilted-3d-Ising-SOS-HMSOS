-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthRequest
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryEnvelopeExterior

import Mathlib.Tactic

/-! # Degree reserve for exterior unary ratio columns -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Pay the power of the differentiated normalizer from a geometric
allowance in the input degree, including zero change. -/
theorem item5_unaryRatio_power_le {x y : ℂ}
    (hx : (95 / 96 : ℝ) ≤ ‖x‖) (hy : (95 / 96 : ℝ) ≤ ‖y‖)
    (hX : ‖x‖ ≤ 97 / 96) (k : ℕ) :
    ‖y⁻¹ ^ k - x⁻¹ ^ k‖ ≤
      18 * ‖y - x‖ * (17 / 16 : ℝ) ^ (k + k) * ‖x⁻¹ ^ k‖ := by
  let R : ℝ := 96 / 95
  let a : ℝ := 17 / 16
  have hx₀ : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hx
  have hy₀ : 0 < ‖y‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hy
  have hx₁ : ‖x⁻¹‖ ≤ R := by
    rw [norm_inv]
    exact (inv_le_inv₀ hx₀ (by norm_num : (0 : ℝ) < 95 / 96)).mpr hx |>.trans_eq (by norm_num [R])
  have hy₁ : ‖y⁻¹‖ ≤ R := by
    rw [norm_inv]
    exact (inv_le_inv₀ hy₀ (by norm_num : (0 : ℝ) < 95 / 96)).mpr hy |>.trans_eq (by norm_num [R])
  have hR : 0 ≤ R := by norm_num [R]
  have ha : 0 ≤ a := by norm_num [a]
  have hdiff := item5_norm_invPower_sub_le (norm_pos_iff.mp hy₀) (norm_pos_iff.mp hx₀) hR hy₁ hx₁ k
  have hk : (k : ℝ) ≤ 16 * a ^ k := by
    have h := one_add_mul_sub_le_pow (a := a) (by norm_num [a]) k
    dsimp only [a] at h ⊢
    linarith
  have hstretch : R * ‖x‖ ≤ a := by
    have h := mul_le_mul_of_nonneg_left hX hR
    dsimp only [R, a] at h ⊢
    linarith
  have hRn : R ^ k ≤ a ^ k * ‖x⁻¹ ^ k‖ := by
    rw [norm_pow, norm_inv, ← mul_pow]
    have hRa : R ≤ a * ‖x‖⁻¹ := by
      exact ((le_div_iff₀ hx₀).mpr hstretch).trans_eq (div_eq_mul_inv _ _)
    exact pow_le_pow_left₀ hR hRa k
  have hR' : 16 * R ≤ 18 := by norm_num [R]
  apply hdiff.trans
  rw [pow_succ]
  calc
    _ = ((k : ℝ) * R ^ k) * R * ‖y - x‖ := by ring
    _ ≤ ((16 * a ^ k) * (a ^ k * ‖x⁻¹ ^ k‖)) * R * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hk hRn (pow_nonneg hR _) (by positivity)) hR) (norm_nonneg _)
    _ = (16 * R) * ‖y - x‖ * a ^ (k + k) * ‖x⁻¹ ^ k‖ := by rw [pow_add]; ring
    _ ≤ _ := by gcongr

/-- A degree allowance raises both terms in the unary colour reserve by
the same multiplier. The input occurrence still uses its original weight. -/
theorem item5_unaryRatio_columnWeight_eq (d : JetKernelOneStepCanonicalSelfIndex)
    (m : ℕ) (ζ : ℂ) (b cΓ : ℝ) {a : ℝ} (ha : 0 < a) :
    item5PositiveUnaryColumnWeight d m (ζ / (a : ℂ) ^ 2) (b / a) cΓ =
      ENNReal.ofReal (a ^ (d.1 + 2)) * item5PositiveUnaryColumnWeight d m ζ b cΓ := by
  have hnorm : ‖ζ / (a : ℂ) ^ 2‖ = ‖ζ‖ / a ^ 2 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hroot : Real.sqrt (2 * ‖ζ / (a : ℂ) ^ 2‖) = Real.sqrt (2 * ‖ζ‖) / a := by
    rw [hnorm, ← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have h1 : 1 / Real.sqrt (2 * ‖ζ / (a : ℂ) ^ 2‖) =
      a * (1 / Real.sqrt (2 * ‖ζ‖)) := by
    rw [hroot, div_div_eq_mul_div, one_mul, mul_one_div]
  have h2 : Real.sqrt cΓ / (b / a) = a * (Real.sqrt cΓ / b) := by
    rw [div_div_eq_mul_div]
    ring
  have hd : d.2.1.val ≤ d.1 := Nat.le_of_lt_succ (Finset.mem_range.mp d.2.1.property)
  have hn : (d.1 - d.2.1.val) + (d.2.1.val + 2) = d.1 + 2 := by omega
  unfold item5PositiveUnaryColumnWeight
  rw [h1, h2, ← ENNReal.ofReal_mul (pow_nonneg ha.le _)]
  congr 1
  have hp : a ^ (d.1 + 2) = a ^ (d.1 - d.2.1.val) * a ^ (d.2.1.val + 2) :=
    (congrArg (a ^ ·) hn).symm.trans (pow_add _ _ _)
  rw [mul_pow, mul_pow, hp]
  ring

/-- The full forward exterior sum with the degree allowance for an
incoming-ratio birth. The old predecessor provides every endpoint tag. -/
theorem Item5PositiveUnaryColumnIndex.degreeEnvelope_of_predecessor
    {D : KernelChart} {j m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ b s c₁ cΓ a : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ (‖1 + KernelChart.z H‖ * cΓ))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hζ : 1 + KernelChart.z H ≠ 0) (ha : 0 < a)
    (hreserve : a * (1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) + Real.sqrt cΓ / b) ≤ 4 / 5)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {cap : ENNReal} (h : Env (item5RelativeOccurrenceRow A pull F w κ b s s) cap) :
    Env (fun u (v : Item5PositiveUnaryExteriorIndex m A) =>
      (v.1.1.datum.external.factorial : ENNReal)⁻¹ *
        (ENNReal.ofReal (a ^ (v.1.1.1 + 2)) * row H Γ g pull F w κ b s u v.1))
      (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
        (4 * jetKernelOneStepSelfConstant * cΓ / (b / a) ^ 2)) * cap) := by
  let ζ := 1 + KernelChart.z H
  let ζ' := ζ / (a : ℂ) ^ 2
  let b' := b / a
  have hΓ : 0 < cΓ := pos_of_mul_pos_right S.gram_pos (norm_nonneg _)
  have hnorm : ‖ζ'‖ = ‖ζ‖ / a ^ 2 := by
    dsimp only [ζ']
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hroot : Real.sqrt (2 * ‖ζ'‖) = Real.sqrt (2 * ‖ζ‖) / a := by
    rw [hnorm, ← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have hres : 1 / Real.sqrt (2 * ‖ζ'‖) + Real.sqrt cΓ / b' ≤ 4 / 5 := by
    refine le_trans ?_ hreserve
    refine le_of_eq ?_
    rw [hroot, show b' = b / a from rfl, div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  refine item5_positiveUnaryExterior_env
    (row := fun u (o : Item5PositiveUnaryColumnIndex m A) =>
      ENNReal.ofReal (a ^ (o.1.1 + 2)) * row H Γ g pull F w κ b s u o) ?_
  refine item5_positiveUnaryColumn_env_of_le h ζ' (div_pos hb ha) hΓ.le hres ?_
  intro u o
  have hrow := row_le H Γ S hκ hb hζ pull F w u o
  have hW := item5_unaryRatio_columnWeight_eq o.1 (m + 1) ζ b cΓ ha
  by_cases hm : o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
  · rw [ite_eq_left hm] at hrow ⊢
    rw [hW, mul_assoc]
    exact mul_le_mul_right hrow _
  · rw [ite_eq_right hm] at hrow ⊢
    exact le_trans (mul_le_mul_right hrow _) (mul_zero _).le

end TiltedIsing.Impl.RG.Packet3
