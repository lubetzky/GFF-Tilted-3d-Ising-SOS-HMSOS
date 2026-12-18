-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialEnvelope

import Mathlib.Tactic

/-! # The initial endpoint switch in both Wick arity sectors -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- One constant controls both Wick arity sectors of the initial endpoint
switch on the common cutoff. The unary sector has no distinct ordinary
endpoint. The branching sector supplies the tag from an untouched child. -/
theorem sourceWick_initialEndpoint_env_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let Y := X.replaceBefore Q.toPrimitive 0
      let s := infraredScale D.shell 0
      let T := D.item5PositiveAddressTransport
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ unary tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 unary)
        (T.wick X Y 0 unary m) F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s
        (infraredScale D.shell 1)) (ENNReal.ofReal (C * (if tag then q else 1) * aIn)) := by
  obtain ⟨Cb, hCb, hBranch⟩ := Item5BranchPlacementLabel.sourceWickBranch_initialEndpoint_env_of_admissible
    hb h₁ hΓ hM hρ hdegree m
  let L := (2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) / ρ ^ (m + 1)
  let C := max Cb L
  refine ⟨C, hCb.trans_le (le_max_left ..), ?_⟩
  intro D P Q J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall
    hP hQ hPQ hpTag hqTag X Y s T keep unary tag
  have htag : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have hcap (A : ℝ) (hA : A ≤ C) :
      ENNReal.ofReal (A * (if tag then q else 1) * aIn) ≤
        ENNReal.ofReal (C * (if tag then q else 1) * aIn) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA htag) hPQ.1)
  cases unary
  · exact (hBranch P Q J F tags hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hQ hPQ hpTag hqTag tag).of_le
      (fun _ _ => le_rfl) (hcap Cb (le_max_left ..))
  · refine (sourceWickUnary_initialEndpoint_env_of_admissible P Q J m F tags hκ hτ hwide hbb
      (zero_lt_one.trans_le hb) hρ hdegree hP hQ hPQ tag).of_le (fun _ _ => le_rfl) ?_
    cases tag
    · let K := (2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)
      change ENNReal.ofReal K * (ENNReal.ofReal aIn / ENNReal.ofReal (ρ ^ (m + 1))) ≤ _
      have hK : 0 ≤ K := by
        have hSelf := jetKernelOneStep_le_self_constant 0
        have hSelf₀ : 0 ≤ jetKernelOneStepSelfConstant := by norm_num at hSelf; linarith
        exact mul_nonneg (by positivity) (by positivity)
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (pow_pos hρ _), ← ENNReal.ofReal_mul hPQ.1,
        ← ENNReal.ofReal_mul hK]
      have he : K * (aIn * (ρ ^ (m + 1))⁻¹) = L * 1 * aIn := by unfold L K; ring
      rw [he]
      exact hcap L (le_max_right ..)
    · exact zero_le

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
