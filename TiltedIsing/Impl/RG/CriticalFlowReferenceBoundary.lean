-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceMemory
import Mathlib.Tactic

/-! # Upper-shell error on the causal reference readouts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- Removing the first quartic from the prescribed flat history costs
two quartic factors and the full memory from shell zero. The change
recomputes all intervening scalar ratios in the same reference readout
(the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_referenceBoundary_on_member
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let A := movingNativeChart (P.O i y)
          let D := physicalNativeShellChart A
          ∀ (t : ℂ), ‖t‖ ≤ e₀ → ∀ J : ℕ,
            let l : Fin (J + 1) → ℂ := fun _ => t
            let l₀ := Function.update l 0 0
            let Z (q : Fin (J + 1) → ℂ) :=
              item4PhysicalCausalRatios A (physicalT2ExtendPrefix q) (J + 1)
            let β := coefficientRgComplexReferencePrefixBeta D J
            ‖Z l - Z l₀‖ ≤ C * ‖t‖ ^ 2 * memory (3 / 4) J 0 ∧
            ‖β l - β l₀‖ ≤ C * ‖t‖ ^ 2 * memory (3 / 4) J 0 := by
  obtain ⟨S,e₀,Cq,Cβ,hS,he₀,hCq,hCβ,hDiff⟩ :=
    physicalItem4_causalReferenceScalarBeta_difference_on_member support hsupport
  let C := max Cq Cβ
  refine ⟨S,e₀,C,hS,he₀,hCq.trans_le (le_max_left _ _),?_⟩
  intro W s b P hs i y A D t ht J l l₀ Z β
  have hSum (c : ℝ) :
      (∑ k : Fin (J + 1), (c * ‖t‖ * memory (3 / 4) J k.val) * ‖l k - l₀ k‖) =
        c * ‖t‖ ^ 2 * memory (3 / 4) J 0 := by
    rw [Finset.sum_eq_single (0 : Fin (J + 1))]
    · simp only [l, l₀, Function.update_self, sub_zero, Fin.val_zero]
      ring
    · intro k _ hk
      simp only [l₀, Function.update_of_ne hk, sub_self, norm_zero, mul_zero]
    · simp
  by_cases hzero : t = 0
  · have hl : l₀ = l := by
      funext k
      by_cases hk : k = 0
      · subst k
        simp [l₀,l,hzero]
      · simp [l₀,hk]
    simp [hl,hzero]
  have he := norm_pos_iff.mpr hzero
  have hBound : ∀ k, ‖l k‖ ≤ 3 * ‖t‖ := fun _ => by
    change ‖t‖ ≤ 3 * ‖t‖
    linarith
  have hBound₀ (k : Fin (J + 1)) : ‖l₀ k‖ ≤ 3 * ‖t‖ := by
    by_cases hk : k = 0
    · subst k
      simpa only [l₀, Function.update_self, norm_zero] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) he.le)
    · simp only [l₀, Function.update_of_ne hk]
      exact hBound k
  obtain ⟨hZ,hβ⟩ := hDiff W s b P hs i y ‖t‖ he ht J l₀ l
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hBound₀)
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hBound)
  change ‖Z l - Z l₀‖ ≤ _ at hZ
  change ‖β l - β l₀‖ ≤ _ at hβ
  rw [hSum] at hZ hβ
  have hMemory : 0 ≤ memory (3 / 4) J 0 := Real.rpow_nonneg (by norm_num) _
  exact ⟨hZ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hMemory),
    hβ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) hMemory)⟩

end TiltedIsing.Impl.RG.Packet3
