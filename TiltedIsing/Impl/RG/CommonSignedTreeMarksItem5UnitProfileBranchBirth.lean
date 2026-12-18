-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileChildBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileCovarianceBirth

import Mathlib.Tactic

/-! # Complete positive-shell branching birth on the common cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel

/-- Sum the complete child, line and residual-entry births of the
fixed source on the original positive branching cutoff. Every ordered
allocation carries the one profile factor per allocated source. -/
theorem unitSourceWickBranch_birth_env_of_admissible
    {D : KernelChart} {b c₁ cΓ M B₀ : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ},
      j + 1 ≤ J → 0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let s := infraredScale D.shell t
      let G := item5UnitProfile k t
      let P₀ := P.toPrimitive.withUnitSource k e v w₀
      let Q₀ := Q.toPrimitive.withUnitSource k e v w₀
      let X := P₀.replaceBefore Q₀ t
      let Y := P₀.replaceBefore Q₀ (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let T := D.item5PositiveAddressTransport
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag o, o ≤ m →
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t o) F (w tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      let A := X.sourceWickAddresses Y t false
      ∀ tag, Env (item5RelativeOccurrenceRow A (T.wick X Y t false m) F (w tag) κ b s
        (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  intro U
  obtain ⟨Cchild, hCchild, hChild⟩ :=
    unitSourceWickBranch_childBirth_env_of_admissible hb hc₁ hcΓ hM hB₀ hdegree m B hB
  let K := max 1 ((Item5InputComponent.all.card : ℝ) * (B + inheritedSingletonConstant b 1))
  have hSingleton : 0 ≤ inheritedSingletonConstant b 1 := by unfold inheritedSingletonConstant; positivity
  have hK (z : Bool) : (Item5InputComponent.all.card : ℝ) *
      (B + if z then 0 else inheritedSingletonConstant b 1) ≤ K := by
    apply le_trans _ (le_max_right _ _)
    cases z
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hSingleton) (Nat.cast_nonneg _)
  obtain ⟨Ccov, hCcov, hCov⟩ := unitSourceWickCovariance_positive_env_of_admissible hb hc₁ hcΓ hM hB₀
    hdegree m (fun _ _ => B) K (le_max_left _ _) (fun _ _ _ => hB) (fun z _ _ => hK z)
  refine ⟨Cchild + Ccov, add_pos hCchild hCcov, ?_⟩
  intro P Q k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hPQ hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred A tag
  have hU : max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M) ≤ U := by
    apply max_le_max le_rfl
    have hcard : (1 : ℝ) ≤ (Item5InputComponent.all.card : ℝ) := by
      exact_mod_cast (Finset.one_le_card.mpr ⟨Item5InputComponent.regular, by simp [Item5InputComponent.all]⟩)
    exact le_mul_of_one_le_left (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hcard
  have hδ' := mul_le_mul_of_nonneg_right hU hδ
  have h₁ := hChild P Q k e v w₀ j J F tags hj hκ hτ hrate hδ hq hsmall hzδ
    (hδ'.trans hUδ) ((mul_le_mul_of_nonneg_left hδ' (div_nonneg hc₁ hcΓ.le)).trans hLam)
    hP hQ hPQ hTagsP hTagsQ hOrd hPred tag
  have h₂ := hCov P Q k e v w₀ j J hj F tags hκ hτ hrate hδ hq hsmall hzδ hUδ hLam hP hQ hPQ hTagsQ
    (hOrd Y (Or.inr rfl)) (hPred Y (Or.inr rfl)) tag
  refine (h₁.add h₂).of_le (fun u v => ?_) ?_
  · let isChild := X.sourceWickMarkKind Y t false (v.1.atAnchor 0) v.2 = .child
    let row := item5RelativeOccurrenceRow A (T.wick X Y t false m) F (w tag) κ b s
      (infraredScale D.shell (t + 1)) u v
    change row ≤ (if isChild then row else 0) + (if ¬isChild then row else 0)
    by_cases h : isChild <;> simp [h]
  · have ha : 0 ≤ a t := (hPQ.2.2.2 t hj).1
    have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
    have hact : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq (congrArg ENNReal.ofReal ?_)
    ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
