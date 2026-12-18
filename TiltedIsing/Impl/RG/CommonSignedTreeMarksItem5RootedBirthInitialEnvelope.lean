-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialChildZero
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryBirthInitial

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import Mathlib.Tactic

/-! # The primitive Wick birth at shell zero -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The shell-zero Wick birth is bounded on its original cutoff for
both arity sectors and both tag choices. The chronological endpoint
change is a separate mark. -/
theorem sourceWick_initialBirth_env_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hCend : 0 ≤ Cend)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
      (Item5InputComponent.all.card : ℝ) * δ ≤ 1 →
      c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
      let s := infraredScale D.shell 0
      let T := D.item5PositiveAddressTransport
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ unary tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 unary)
        (T.wick X Y 0 unary m) F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s
        (infraredScale D.shell 1)) (ENNReal.ofReal (C * (if tag then q else 1) * a 0)) := by
  obtain ⟨Cu, hCu, hUnary⟩ :=
    sourceWickUnary_initialBirth_env_of_admissible (Cend := Cend) (c₁ := c₁)
      (zero_lt_one.trans_le hb) hΓ hM hρ hdegree m
  obtain ⟨Cb, hCb, hCov⟩ :=
    sourceWickCovariance_zero_env_of_admissible hb h₁ hΓ hM hρ hCend hdegree m
  refine ⟨max Cu Cb, hCu.trans_le (le_max_left _ _), ?_⟩
  intro D P Q J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hq hz hδ₁ hsmall
    hP hQ hPQ hTags X Y s T keep unary tag
  have ha : 0 ≤ a 0 := (hPQ.2.2.2 0 (Nat.zero_le J)).1
  have hq' : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have hcap (C : ℝ) (h : C ≤ max Cu Cb) :
      ENNReal.ofReal (C * (if tag then q else 1) * a 0) ≤
        ENNReal.ofReal (max Cu Cb * (if tag then q else 1) * a 0) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hq') ha)
  cases unary
  · have hchild := Item5BranchPlacementLabel.sourceWickBranch_initialBirthChild_env_zero
      P.toPrimitive Q.toPrimitive hP.1 hQ.1 m F hκ (zero_le_one.trans hb) τ tags tag
    have hcov := hCov P Q J F tags hκ hτ hwide hrate hbb hδ hq hδ₁ hsmall hP hQ hPQ hTags tag
    refine (hchild.add hcov).of_le (fun u v => ?_) ?_
    · let A := X.sourceWickAddresses Y 0 false
      let isChild := X.sourceWickMarkKind Y 0 false (v.1.atAnchor 0) v.2 = .child
      let row := item5RelativeOccurrenceRow A (T.wick X Y 0 false m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s (infraredScale D.shell 1) u v
      change row ≤ (if isChild then row else 0) + (if ¬isChild then row else 0)
      by_cases h : isChild <;> simp [h]
    · rw [zero_add]
      exact hcap Cb (le_max_right _ _)
  · refine (hUnary P Q J F tags hκ hτ hwide hbb hz hP hQ hPQ tag).of_le (fun _ _ => le_rfl) ?_
    cases tag
    · simpa only [Bool.false_eq_true, ite_false, mul_one] using hcap Cu (le_max_left _ _)
    · exact zero_le

/-- On the shell-zero unary row the chronological endpoint mark is
controlled by the paid initial source difference. The positive word
occupies the sole child, so this row has no distinct ordinary tag. -/
theorem sourceWickUnary_initialEndpoint_env_of_admissible
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J m : ℕ)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ}
    {a : ℕ → ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide) (hbb : b ≤ bWide)
    (hb : 0 < b) (hρ : 0 < ρ) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J) (tag : Bool) :
    let X := P.toPrimitive
    let Y := X.replaceBefore Q.toPrimitive 0
    let s := infraredScale D.shell 0
    let T := D.item5PositiveAddressTransport
    let keep (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 true) (T.wick X Y 0 true m) F w κ b s
      (infraredScale D.shell 1))
      (if tag then 0 else ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
        (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) * (ENNReal.ofReal aIn / ENNReal.ofReal (ρ ^ (m + 1)))) := by
  intro X Y s T keep w
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hκWide : κ ≤ κWide := by linarith
  have hSeed : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
      κWide b s ρ ≤ ENNReal.ofReal aIn :=
    (sourceEndpoint_le_of_degree _ hb.le hbb hs).trans hPQ.2.2.1
  have hPred := X.initialSourceChangeOccurrence_env_of_endpointMass Y hP.2.2.2.2.1 hQ.2.2.2.2.1
    hκ hb.le hρ hτ hwide m F keep hSeed
  have hPrim : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    have h := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using h
  obtain ⟨G⟩ := hPrim
  have hz : (X.history 0).2 = 0 := hP.1
  have hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hrow := X.sourceWickUnary_env_of_shellControl Y 0 m hκ hb F τ keep rfl rfl rfl
    (G.lowerRate hκ hκWide) rfl (by rw [hz, add_zero]; exact one_ne_zero) hreserve hPred
  refine hrow.of_le (fun _ _ => le_rfl) ?_
  cases tag <;> simp [keep]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
