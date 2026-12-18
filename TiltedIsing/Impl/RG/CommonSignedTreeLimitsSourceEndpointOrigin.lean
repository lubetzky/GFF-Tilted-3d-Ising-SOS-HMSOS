-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceRelativeHead

import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceRelativeHead
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

/-! # Source endpoint mass at one relative pin -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceEndpoint_coefficient_translate
    {p : Fin 2 → ℝ × ℝ} {U : PosWord → Raw} (hU : SourceTranslation p U)
    {m : ℕ} (y : Pt) (κ b s : ℝ) (i : SourceJointIndex m 0) :
    ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords U)
      (sourceJointIndexTranslate m y i)‖ =
    ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords U) i‖ := by
  let k := sourceJointIndexTranslate m y i
  have h := hU m i.2.1.val k.2.1.val y (sourceJointIndexTranslate_source y i)
    i.1 i.2.2.1 i.2.2.2
  have hweight := sourceJointIndexTranslate_weight y κ b s i
  change item5JointWeight κ b s k.2.2.1 (Fin.append k.2.2.2 (anchor ∘ k.2.1.val)) =
    item5JointWeight κ b s i.2.2.1 (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) at hweight
  have hwords (e : Fin (m + 1) → CoefficientRgEdge) :
      List.ofFn e = e 0 :: List.ofFn (e ∘ Fin.succ) := List.ofFn_succ
  change ‖(item5JointWeight κ b s k.2.2.1 (Fin.append k.2.2.2 (anchor ∘ k.2.1.val)) : ℂ) *
    Item5Expansion.positiveWords U (List.ofFn k.2.1.val) k.1 k.2.2.1 k.2.2.2‖ =
    ‖(item5JointWeight κ b s i.2.2.1 (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) : ℂ) *
    Item5Expansion.positiveWords U (List.ofFn i.2.1.val) i.1 i.2.2.1 i.2.2.2‖
  rw [hweight, hwords k.2.1.val, hwords i.2.1.val]
  simp only [Item5Expansion.positiveWords]
  have hk :
      U (k.2.1.val 0, List.ofFn (k.2.1.val ∘ Fin.succ)) k.1 k.2.2.1 k.2.2.2 =
        U (i.2.1.val 0, List.ofFn (i.2.1.val ∘ Fin.succ)) i.1 i.2.2.1 i.2.2.2 *
          renormalizedLatticeCharacter (jetWordMomentum p i.2.2.1) y := by
    rcases i with ⟨n, e, a, x⟩
    exact h
  rw [hk, norm_mul, norm_mul, renormalizedLatticeCharacter_norm, mul_one, norm_mul]

/-- A translation-covariant endpoint has the same absolute joint
coefficient mass at every first-source pin. This applies to differences
of endpoints with the same character, including repeated source words. -/
theorem sourceEndpoint_jointCoefficient_mass_eq_origin
    {p : Fin 2 → ℝ × ℝ} {U : PosWord → Raw} (hU : SourceTranslation p U)
    (m : ℕ) (y : Pt) (κ b s : ℝ) :
    (∑' i : SourceJointIndex m y,
      ENNReal.ofReal ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords U) i‖) =
    ∑' i : SourceJointIndex m 0,
      ENNReal.ofReal ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords U) i‖ := by
  rw [← (sourceJointIndexTranslate m y).tsum_eq]
  exact tsum_congr fun i => congrArg ENNReal.ofReal (sourceEndpoint_coefficient_translate hU y κ b s i)

/-- The source endpoint mass can be evaluated by summing relative
coefficients at the origin, with the original source-radius factor. -/
theorem sourceEndpointMass_eq_origin_of_translation
    {p : Fin 2 → ℝ × ℝ} {U : PosWord → Raw} (hU : SourceTranslation p U)
    (κ : ℝ) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (ρ : ℝ) :
    item5EndpointMass (Item5Expansion.positiveWords U) κ b s ρ =
      ∑' m : ℕ, ENNReal.ofReal (ρ ^ (m + 1)) *
        ∑' i : SourceJointIndex m 0,
          ENNReal.ofReal ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords U) i‖ := by
  classical
  unfold item5EndpointMass
  apply tsum_congr
  intro m
  congr 1
  rw [sourceJointCoefficient_tsum_ofReal_norm κ hb hs]
  apply tsum_congr
  intro n
  unfold jointSectorMass
  let isolate (e : PosWord) (k : ℕ) (a : Fin k → JetLeg) (x : Fin k → Pt) :=
    if k = n then U e k a x else 0
  have hIso : SourceTranslation p isolate := by
    intro m e f y h k a x
    by_cases hk : k = n
    · simpa only [isolate, if_pos hk] using hU m e f y h k a x
    · simp only [isolate, if_neg hk, zero_mul]
  have hCut (y : Pt) (k : ℕ) (e : Item5PinnedSources m y) (a : Fin k → JetLeg) (x : Fin k → Pt) :
      Item5Expansion.positiveWords isolate (List.ofFn e.val) k a x =
        if k = n then Item5Expansion.positiveWords U (List.ofFn e.val) k a x else 0 := by
    rw [List.ofFn_succ]
    rfl
  let mass (y : Pt) := ∑' e : Item5PinnedSources m y, ∑' a : Fin n → JetLeg, ∑' x : Fin n → Pt,
    ENNReal.ofReal (‖Item5Expansion.positiveWords U (List.ofFn e.val) n a x‖ *
      (b ^ n / n.factorial) * s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
      Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val))))
  have hRead (y : Pt) :
      (∑' i : SourceJointIndex m y,
        ENNReal.ofReal ‖sourceJointCoefficient κ b s (Item5Expansion.positiveWords isolate) i‖) =
        mass y := by
    rw [sourceJointCoefficient_tsum_ofReal_norm κ hb hs]
    rw [tsum_eq_single n]
    · simp only [hCut, ite_true, mass]
    · intro k hk
      simp only [hCut, if_neg hk, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]
  change (⨆ y, mass y) = mass 0
  apply le_antisymm (iSup_le ?_) (le_iSup mass 0)
  intro y
  rw [← hRead y, ← hRead 0]
  exact (sourceEndpoint_jointCoefficient_mass_eq_origin hIso m y κ b s).le

end TiltedIsing.Impl.RG.Packet3
