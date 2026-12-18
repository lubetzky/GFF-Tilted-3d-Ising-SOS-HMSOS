-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.QuarticPrefixBootstrap
public import TiltedIsing.Impl.Reference.C3QuarticSelection
import all TiltedIsing.Impl.Reference.C3QuarticSelection
import Mathlib.Tactic

/-! # Guarded increment inequality for the receiving induction -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A half-rate defect at the current stop and the flat-history estimate
supply the increment inequality for the finite-prefix bootstrap. -/
theorem selectedNativeQuartic_prefixIncrement_of_flatBeta_and_halfRateDefect
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r L : ℝ, 0 < S ∧ 0 < r ∧ 0 ≤ L ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let q (k : ℕ) := packet7C3ComplexQuartic D k g
        let β := coefficientRgComplexReferencePrefixBeta D j
        let τ := (2 : ℝ) ^ (-(1/2 : ℝ))
        let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
        ∀ {ε C F : ℝ}, 0 < ε → ε ≤ r → 0 ≤ C → 0 ≤ F →
        (∀ k ≤ j, ‖q k‖ ≤ ε) →
        ‖β (fun _ => q j)‖ ≤ C * ‖q j‖^2 * τ^j →
        ‖(q (j+1) - q j) - β (fun k => q k.val)‖ ≤ F * ‖g‖ * τ^j →
        ‖q (j+1) - q j‖ ≤ max (F+C) L * (‖g‖ + ‖q j‖^2) * τ^j +
          max (F+C) L * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ := by
  obtain ⟨S,r,_,L,hS,hr,_,hL,hMemory⟩ :=
    physicalItem4_causalReferenceScalarBeta_difference_on_member support hsupport
  let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
  have hσ : σ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨S,r,L * (1-σ)⁻¹,hS,hr,by positivity,?_⟩
  intro W b s P hs i g j D q β τ σ' ε C F hε hεr hC hF hPrefix hFlat hDefect
  let p : Fin (j+1) → ℂ := fun _ => q j
  let v : Fin (j+1) → ℂ := fun k => q k.val
  let B := max (F+C) (L * (1-σ)⁻¹)
  have hV : ‖v‖ ≤ 3*ε := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (hPrefix k.val (Nat.le_of_lt_succ k.isLt)).trans (by linarith)
  have hP : ‖p‖ ≤ 3*ε :=
    (pi_norm_const_le (q j)).trans ((hPrefix j le_rfl).trans (by linarith))
  have hMem : ‖β v - β p‖ ≤ (L * (1-σ)⁻¹) * ε *
      ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ := by
    have h := (hMemory W s b P hs i.1 i.2 ε hε hεr j p v hP hV).2
    exact h.trans ((quarticPrefixMemory_le q (L*ε) (by positivity)).trans_eq (by ring))
  have hOne : F * ‖g‖ + C * ‖q j‖^2 ≤ B * (‖g‖ + ‖q j‖^2) := by
    have hF' : F ≤ B := (le_add_of_nonneg_right hC).trans (le_max_left _ _)
    have hC' : C ≤ B := (le_add_of_nonneg_left hF).trans (le_max_left _ _)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hF' (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hC' (sq_nonneg _))
  have hTwo : (L * (1-σ)⁻¹) * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ ≤
      B * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)
      (Finset.sum_nonneg fun _ _ => by dsimp [σ]; positivity)
  calc
    ‖q (j+1) - q j‖ ≤ ‖(q (j+1) - q j) - β v‖ + ‖β v - β p‖ + ‖β p‖ := by
      calc
        _ ≤ ‖(q (j+1) - q j) - β v‖ + ‖β v‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := by linarith [norm_le_norm_sub_add (β v) (β p)]
    _ ≤ (F * ‖g‖ + C * ‖q j‖^2) * τ^j +
        (L * (1-σ)⁻¹) * ε * ∑ k ∈ Finset.range j, σ^(j-k) * ‖q (k+1) - q k‖ := by
      rw [add_mul]
      linarith
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hOne (by dsimp [τ]; positivity)) hTwo

end TiltedIsing.Impl.Reference.Packet7R1
