-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCovarianceProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileWickBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialChildZero
import Mathlib.Tactic

/-! # The primitive unit-source switch at shell zero -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant
  sourceWickCovariance_zero_env_of_relativeEnvelopes sourceWickBranch_initialBirthChild_env_zero)

/-- The shell-zero covariance switch bounds the original untrimmed
unit numerator, with complete unary and branching Wick rows and a common
unit profile. The child-source change is zero at this switch. -/
theorem unitSourceFieldMarksAtPin_zeroBirth_le_of_admissible (D : KernelChart) :
    ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        (J : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
        0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
        (Item5InputComponent.all.card : ℝ) * δ ≤ 1 →
        c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1 →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        let P₀ := P.toPrimitive.withUnitSource k e v w
        let Q₀ := Q.toPrimitive.withUnitSource k e v w
        let X := P₀.replaceBefore Q₀ 0
        let Y := P₀.replaceBefore Q₀ 1
        let s := infraredScale D.shell 1
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
        ∀ tag u, item5SourceAddressMassAtPin
          (fun p => (X.addressFieldMarks Y 0 p (X.addressRemainder 0)
            (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ (keep tag)))
          κ b (infraredScale D.shell 0) s 0 u ≤
          C * (if tag then ENNReal.ofReal q else 1) *
            ENNReal.ofReal (a 0 * item5UnitProfile k 0) := by
  intro b c₁ cΓ M hb hc₁ hcΓ hM hdegree
  obtain ⟨C, hC, branch⟩ := sourceWickCovariance_zero_env_of_relativeEnvelopes hb hc₁ hcΓ hM hdegree 0
  let U := (2 : ℝ)⁻¹ * (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)
  let V := 32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let S := inheritedSingletonConstant b 1
  let W := (18 * U + (193 / 96) * V) * S
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant :=
    zero_le_one.trans (by simpa using jetKernelOneStep_le_self_constant 0)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨ENNReal.ofReal W + ENNReal.ofReal (C * S),
    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ?_⟩
  intro P Q k e v w J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hκ hτ hwide hrate hbb
    hδ hq hz hδ₁ hsmall hP hQ hDiff hTag P₀ Q₀ X Y t keep tag u
  let s := infraredScale D.shell 0
  let T := D.item5PositiveAddressTransport
  let weight z := Item5AddressFamily.allSegmentsWeight D τ (keep z)
  let g := item5UnitProfile k 0
  let act := if tag then ENNReal.ofReal q else 1
  have hg : 0 ≤ g := by unfold g item5UnitProfile memory; split <;> positivity
  have ha := (hDiff.2.2.2 0 (Nat.zero_le J)).1
  have hPred (j o : ℕ) (z : Bool) :
      let Z := P₀.replaceBefore Q₀ j
      Env (item5RelativeOccurrenceRow (Z.addressRemainder 0) (T.remainder Z 0 o)
        F (weight z) κ b s s) (if z then 0 else ENNReal.ofReal ((S * g) ^ (o + 1))) := by
    intro Z
    rw [show Z = (P.toPrimitive.replaceBefore Q.toPrimitive j).withUnitSource k e v w from
      (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w j).symm]
    refine (unitSource_initialSourceEnv_of_profile (P.toPrimitive.replaceBefore Q.toPrimitive j) k e v w
      (zero_le_one.trans hb) hτ hwide F tags o z).of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.ofReal_pow (mul_nonneg hS hg)]
  let P' : Item5PrescribedExpansion D := ⟨P₀.toItem5Expansion, P.oldPair, P.outgoing⟩
  let Q' : Item5PrescribedExpansion D := ⟨Q₀.toItem5Expansion, Q.oldPair, Q.outgoing⟩
  have hrate₀ : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) := by positivity
  obtain ⟨_, _, _, hrel⟩ := hDiff.2.2.2 0 (Nat.zero_le J)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcov := branch P' Q' F tags hκ hτ hwide hδ hq ha (mul_nonneg hS hg) hδ₁ hsmall
    (KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
      (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2)
    (KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
      (hQ.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2)
    (hrel.lowerRate hrate) hP.1 hQ.1
    ((joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hQ.2.1)
    (fun h => (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hTag.1 h)) (hPred 1) tag
  have hChild := sourceWickBranch_initialBirthChild_env_zero P₀ Q₀ hP.1 hQ.1 0 F hκ
    (zero_le_one.trans hb) τ tags tag
  have hact : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have hAct : act = ENNReal.ofReal (if tag then q else 1) := by cases tag <;> simp [act]
  have hCost : ENNReal.ofReal (C * (if tag then q else 1) * a 0 * (S * g)) =
      ENNReal.ofReal (C * S) * act * ENNReal.ofReal (a 0 * g) := by
    rw [hAct, ← ENNReal.ofReal_mul (mul_nonneg hC.le hS),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le hS) hact)]
    exact congrArg ENNReal.ofReal (by ring)
  have hBranch : Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 false)
      (T.wick X Y 0 false 0) F (weight tag) κ b s t) (ENNReal.ofReal (C * S) * act * ENNReal.ofReal (a 0 * g)) := by
    refine (hChild.add hcov).of_le (fun u i => ?_) ?_
    · let child := X.sourceWickMarkKind Y 0 false (i.1.atAnchor 0) i.2 = .child
      let row := item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 false)
        (T.wick X Y 0 false 0) F (weight tag) κ b s t u i
      change row ≤ (if child then row else 0) + (if ¬child then row else 0)
      by_cases h : child <;> simp [h]
    · simp only [zero_add, pow_one]
      exact hCost.le
  let B (_ : Bool) := ENNReal.ofReal (S * g)
  have hPred' (j : ℕ) (z : Bool) :
      let Z := P₀.replaceBefore Q₀ j
      Env (item5RelativeOccurrenceRow (Z.addressRemainder 0) (T.remainder Z 0 0)
        F (weight z) κ b s s) ((if z then ENNReal.ofReal q else 1) * B z) := by
    intro Z
    refine (hPred j 0 z).of_le (fun _ _ => le_rfl) ?_
    cases z <;> simp [B]
  have hκWide : κ ≤ κWide := by linarith
  have hUnary := unitSourceWickUnary_birth_env_of_admissible P Q k e v w 0 0 J (Nat.zero_le J)
    F τ tags hκ hκWide (zero_lt_one.trans_le hb) hcΓ hM hdegree hz hP hQ hDiff
    (ENNReal.ofReal q) B B (hPred' 0) (hPred' 1) tag
  have hUnary' : Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 true)
      (T.wick X Y 0 true 0) F (weight tag) κ b s t) (ENNReal.ofReal W * act * ENNReal.ofReal (a 0 * g)) := by
    refine hUnary.of_le (fun _ _ => le_rfl) ?_
    simp only [zero_add, pow_one]
    change act * ((ENNReal.ofReal (18 * a 0) * ENNReal.ofReal U * B tag) +
      (ENNReal.ofReal ((193 / 96) * a 0) * ENNReal.ofReal V * B tag)) ≤ _
    unfold B
    rw [hAct, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18 * a 0),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18 * a 0 * U),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (193 / 96) * a 0),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (193 / 96) * a 0 * V),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hact, ← ENNReal.ofReal_mul (by unfold W; positivity),
      ← ENNReal.ofReal_mul (by unfold W; positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by unfold W; ring))
  let cap (unary : Bool) := (if unary then ENNReal.ofReal W else ENNReal.ofReal (C * S)) *
    act * ENNReal.ofReal (a 0 * g)
  have hWick (unary : Bool) : Env (item5RelativeOccurrenceRow
      (X.sourceWickAddresses Y 0 unary) (T.wick X Y 0 unary 0) F (weight tag) κ b s t)
      (cap unary) := by
    cases unary
    · exact hBranch
    · exact hUnary'
  refine (X.sourceFieldMarksAtPin_le_of_wickEnvelopes Y 0 0 F κ b τ (keep tag) cap hWick u).trans_eq ?_
  simp only [cap, ite_true, Bool.false_eq_true, ite_false, g, act, add_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
