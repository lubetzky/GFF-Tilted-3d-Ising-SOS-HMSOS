-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCovarianceProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialProfileBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveProfileWick
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSeeds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitInitialEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileAllDepth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileBranchBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileChildBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileCovarianceBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileUnaryBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileWickBirth
public import TiltedIsing.Impl.RG.RouteBUniformItem5UnitWeighted
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialChildZero
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthActivitySeries
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel
open Item5InputComponent (birthLocalSize)

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceFieldMarksAtPin_endpoint_le_of_admissible_uniform :
    ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ (D : KernelChart) (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        (J : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
        0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        P.OrdinaryEndpointBudget κWide bWide J tags q →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        let X := P.toPrimitive.withUnitSource k e v w
        let Y := X.replaceBefore (Q.toPrimitive.withUnitSource k e v w) 0
        let t := infraredScale D.shell 1
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
        ∀ tag u, item5SourceAddressMassAtPin
          (fun p => (X.addressFieldMarks Y 0 p (X.addressRemainder 0)
            (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ (keep tag)))
          κ b (infraredScale D.shell 0) t 0 u ≤
          C * (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal (aIn * item5UnitProfile k 0) := by
  intro b c₁ cΓ M hb hc₁ hcΓ hM hdegree
  let L := item5SourceAllocationCount (c₁ / cΓ) 0
  let S := inheritedSingletonConstant b 1
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  refine ⟨L * ENNReal.ofReal S, ENNReal.mul_lt_top (item5SourceAllocationCount_lt_top _ _)
    ENNReal.ofReal_lt_top, ?_⟩
  intro D P Q k e v w J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hQ hDiff hPT hQT X Y t keep tag u
  let Q₀ := Q.toPrimitive.withUnitSource k e v w
  let s := infraredScale D.shell 0
  let T := D.item5PositiveAddressTransport
  let weight a := Item5AddressFamily.allSegmentsWeight D τ (keep a)
  let G := ENNReal.ofReal (S * item5UnitProfile k 0)
  have hY : Y = (P.toPrimitive.replaceBefore Q.toPrimitive 0).withUnitSource k e v w :=
    (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w 0).symm
  have hz : (X.history 0).2 = 0 := hP.1
  have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hBranchControl : D.item5ShellControl 0 (X.paired 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    have hpair : X.paired 0 = P.oldPair 0 := by
      change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
      rw [hP.1, add_zero, item5_rescalePairing_one]
    rw [hpair]
    exact KernelChart.item5ShellControl_initial_lowerRate (by positivity) hrate hPrim
  have hUnaryControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
  obtain ⟨S₀⟩ := hUnaryControl
  have hBranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hOrd (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    rcases hZ with rfl | rfl
    · exact (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hP.2.1
    · exact (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hQ.2.1
  have hTag (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (ht : none ∈ tags) :
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    rcases hZ with rfl | rfl
    · exact (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hPT.1 ht)
    · exact (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hQT.1 ht)
  have hOrdDiff :
      wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have he : Y.ordinary.add (X.ordinary.smul (-1)) =
        (P.ordinary.add (Q.ordinary.smul (-1))).smul (-1) := by
      apply JetKernel.ext_value
      funext n l x
      simp only [X, Y, Item5PrimitivePrefix.replaceBefore, Item5PrimitivePrefix.withUnitSource,
        toPrimitive, JetKernel.add, JetKernel.smul, neg_one_mul, neg_add_rev, neg_neg]
    rw [he, wickJoinedNormAt_neg]
    exact (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hDiff.2.1
  have hMark o tag : Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y 0)
      (T.marked X Y 0 o) F (weight tag) κ b s s) 0 := by
    rw [hY]
    exact P.toPrimitive.withUnitSource_addressRemainderChange_zero_env
      (P.toPrimitive.replaceBefore Q.toPrimitive 0) k e v w o F (weight tag) κ b
  have hSide o tag z : Env (item5RelativeOccurrenceRow
      (Item5ChildRequest.siblingSide (X.addressRemainder 0) (Y.addressRemainder 0) z)
      (siblingRelativeTransport X Y 0 z o) F (weight tag) κ b s s) (if tag then 0 else G ^ (o + 1)) := by
    cases z
    · exact unitSource_initialSourceEnv_of_profile P.toPrimitive k e v w
        (zero_le_one.trans hb) hτ hwide F tags o tag
    · rw [hY]
      exact unitSource_initialSourceEnv_of_profile (P.toPrimitive.replaceBefore Q.toPrimitive 0) k e v w
        (zero_le_one.trans hb) hτ hwide F tags o tag
  have hBranch := sourceWickBranch_initialEndpoint_env_of_relativeEnvelopes X Q₀ [e] rfl F tags
    (G := G) ENNReal.ofReal_lt_top hκ hτ (zero_lt_one.trans_le hb) hwide hc₁ hcΓ hM
    hδ hδ₁ hsmall hz hBranchReserve hBranchControl hOrd hTag hOrdDiff hMark hSide tag
  have hκWide : κ ≤ κWide := by linarith
  have hUnaryReserve : 1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hUnary := X.sourceWickUnary_env_of_shellControl Y 0 0 hκ (zero_lt_one.trans_le hb) F τ
    (keep tag) rfl rfl rfl (S₀.lowerRate hκ hκWide) rfl (by rw [hz, add_zero]; exact one_ne_zero)
    hUnaryReserve (hMark 0 tag)
  let act := if tag then ENNReal.ofReal q else 1
  let cap (unary : Bool) := if unary then 0 else act * (ENNReal.ofReal aIn * G) * L
  have hWick (unary : Bool) : Env (item5RelativeOccurrenceRow
      (X.sourceWickAddresses Y 0 unary) (T.wick X Y 0 unary 0) F (weight tag) κ b s t)
      (cap unary) := by
    cases unary
    · simpa only [cap, Bool.false_eq_true, ite_false, List.length_nil, zero_add, pow_one, L, act] using hBranch
    · simpa only [cap, ite_true, mul_zero] using hUnary
  refine (X.sourceFieldMarksAtPin_le_of_wickEnvelopes Y 0 0 F κ b τ (keep tag) cap hWick u).trans_eq ?_
  simp only [cap, Bool.false_eq_true, ite_true, ite_false, zero_add]
  unfold G act
  rw [ENNReal.ofReal_mul hS, ENNReal.ofReal_mul hDiff.1]
  ac_rfl

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceFieldMarksAtPin_zeroBirth_le_of_admissible_uniform :
    ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ (D : KernelChart) (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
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
  intro D P Q k e v w J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hκ hτ hwide hrate hbb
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

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceFieldRowsAtPin_zero_le_of_admissible_uniform
    {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∃ C : ENNReal, C < ⊤ ∧
    ∀ (D : KernelChart) (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q ρ Cend Cz Cs η : ℝ} {J : ℕ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.withUnitSource k e v w
      let keep (tag : Bool) : List (Option ℕ) → Prop :=
        if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
      ∀ tag u, item5SourceAddressMassAtPin
        (fun p => (X.addressFieldRows 0 p (X.addressRemainder 0)).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b
        (infraredScale D.shell 0) (infraredScale D.shell 1) 0 u ≤
          C * (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal (item5UnitProfile k 0) := by
  intro b hb hdegree
  let lam := c₁ / cΓ
  let S := inheritedSingletonConstant b 1
  let U := item5SourceUnaryCost cΓ b
  let L := ENNReal.ofReal (2 * lam) + item5SourceAllocationCount lam 0
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 0 ≤ U := item5SourceUnaryCost_nonneg hcΓ.le
  refine ⟨(ENNReal.ofReal U + L) * ENNReal.ofReal S, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, item5SourceAllocationCount_lt_top lam 0⟩⟩) ENNReal.ofReal_lt_top
  intro D P k e v w F tags κ κWide τ bWide δ q ρ Cend Cz Cs η J hκ hτ hwide hrate hbb
    hδ hδ₁ hq hsmall hP hTag X keep tag u
  let s := infraredScale D.shell 0
  let weight := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let t := infraredScale D.shell 1
  let Q := if tag then ENNReal.ofReal q else 1
  let G := ENNReal.ofReal (item5UnitProfile k 0 * S)
  have hG : 0 ≤ item5UnitProfile k 0 := by unfold item5UnitProfile memory; split <;> positivity
  have hz : (X.history 0).2 = 0 := hP.1
  have hpair : X.paired 0 = P.oldPair 0 := by
    change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
    rw [hP.1, add_zero, item5_rescalePairing_one]
  have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hBranchControl : D.item5ShellControl 0 (X.paired 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    rw [hpair]
    exact KernelChart.item5ShellControl_initial_lowerRate (by positivity) hrate hPrim
  have hUnaryControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
  obtain ⟨S₀⟩ := hUnaryControl
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOrd : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ :=
    (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hP.2.1
  have hOrdTag (ht : none ∈ tags) : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q :=
    (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hTag.1 ht)
  have hPred (a : Bool) : Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep a)) κ b s s) (if a then 0 else G) := by
    have h := unitSource_initialSourceEnv_of_profile P.toPrimitive k e v w
      (zero_le_one.trans hb) hτ hwide F tags 0 a
    have hkeep : (fun ts : List (Option ℕ) => a = true → ∃ v ∈ ts, v ∈ tags) = keep a := by
      cases a <;> simp [keep]
    have hG' : G = ENNReal.ofReal (inheritedSingletonConstant b 1 * item5UnitProfile k 0) :=
      congrArg ENNReal.ofReal (mul_comm _ _)
    simpa only [hkeep, zero_add, pow_one, hG'] using h
  have hUnaryReserve :
      1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hBranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hκw : κ ≤ κWide := by linarith
  have hp : X.paired 0 = rescalePairing (P.oldPair 0) (1 + (X.history 0).2) := rfl
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 0 hκ (zero_lt_one.trans_le hb) F weight
    (S₀.lowerRate hκ hκw) hp
    (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve (hPred tag)
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_predecessorEnvelope
    X hz [e] rfl pivot F tags (G := G) ENNReal.ofReal_lt_top hκ hτ (zero_lt_one.trans_le hb)
    hwide hc₁ hcΓ hM hδ hδ₁ hsmall hBranchReserve hBranchControl hOrd hOrdTag
    (fun o a ho => by
      have he : o = 0 := Nat.eq_zero_of_le_zero ho
      subst o
      simpa only [zero_add, pow_one] using hPred a) tag
  have hBranch' : Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 0) F weight κ b s t) (Q * G * L) := by
    refine hBranch.of_le (fun _ _ => le_rfl) ?_
    change Q * G ^ [e].length * ((if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + _) ≤ _
    rw [show [e].length = 1 by rfl, pow_one]
    apply mul_le_mul_right
    change (if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + item5SourceAllocationCount lam 0 ≤ L
    apply add_le_add ?_ le_rfl
    cases tag
    · exact ENNReal.ofReal_le_ofReal (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁
          (mul_nonneg zero_le_two (div_nonneg hc₁ hcΓ.le)))
    · exact le_rfl
  have hWick := X.unchangedWick_env_of_arity 0 0 F τ (keep tag) hUnary hBranch'
  refine (item5SourceAddressMassAtPin_le_of_occurrenceEnvelope _ _ F weight κ b s t u hWick).trans ?_
  have hE : (if tag then 0 else G) ≤ Q * G := by cases tag <;> simp [Q]
  have hU' : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (0 + 1 : ℕ) * U) ≤ ENNReal.ofReal U := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hU (by norm_num)
  refine (add_le_add (mul_le_mul' hU' hE) le_rfl).trans_eq ?_
  unfold G
  rw [ENNReal.ofReal_mul hG]
  ring

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceFieldRowsAtPin_positive_le_of_predecessors_uniform
    {b c₁ cΓ M B₀ B : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz Cs δ q η : ℝ},
      j + 1 ≤ J → 0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.withUnitSource k e v w₀
      let n := j + 1
      let s := infraredScale D.shell n
      let t := infraredScale D.shell (n + 1)
      let G := item5UnitProfile k n
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      (∀ tag, Item5OrdinaryRow.mass
        (fun r => (X.addressRemainder n r.slot).cutoffMass F (w tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ o ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n o) F (w tag) κ b s s)
        (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      ∀ tag u, item5SourceAddressMassAtPin
        (fun p => (X.addressFieldRows n p (X.addressRemainder n)).cutoffMass F (w tag))
        κ b s t m u ≤ ENNReal.ofReal (C * (if tag then q else 1) * G ^ (m + 1)) := by
  let lam := c₁ / cΓ
  let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
  let E := max 1 (B + inheritedSingletonConstant b 1)
  let K := ENNReal.ofReal E
  let D₁ := ENNReal.ofReal (4 * lam * E) + K ^ (m + 3) * item5SourceAllocationCount lam m
  let C := ENNReal.ofReal (item5SourceUnaryCost cΓ b) * ENNReal.ofReal B +
    ENNReal.ofReal U * D₁
  have hE : 0 ≤ E := zero_le_one.trans (le_max_left ..)
  have hK : 1 ≤ K := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left ..)
  have hU : 1 ≤ U := le_max_left ..
  have hC : C < ⊤ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩)⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (item5SourceAllocationCount_lt_top lam m)
  have hsingle : 0 ≤ inheritedSingletonConstant b 1 := by unfold inheritedSingletonConstant; positivity
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have hB' : ENNReal.ofReal B ≤ K := ENNReal.ofReal_le_ofReal
    ((le_add_of_nonneg_right hsingle).trans (le_max_right ..))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro AD D P k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η hj hκ hτ hrate hδ hq hsmall hzδ hP hTag
    X n s t G keep w U' hUδ hLam hOrd hSide tag u
  let A (tag : Bool) := ENNReal.ofReal (if tag then q else 1)
  let grow := ENNReal.ofReal G
  have hkeep (tag : Bool) :
      (if tag then fun ts : List (Option ℕ) => ∃ v ∈ ts, v ∈ tags else fun _ => True) = keep tag := by
    cases tag <;> simp [keep]
  have hA (z : Bool) : (if z then ENNReal.ofReal q else 1) = A z := by cases z <;> simp [A]
  have hPred (o : ℕ) (ho : o ≤ m) (z : Bool) :
      Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n o) F (w z) κ b s s)
        (A z * grow ^ (o + 1) * ENNReal.ofReal B) := by
    have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
    have ha : 0 ≤ (if z then q else 1 : ℝ) := by cases z <;> simp [hq]
    rw [← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
    exact hSide o ho z
  have hSingle' (p : Prop) [Decidable p] :
      ENNReal.ofReal B + (if p then ENNReal.ofReal (inheritedSingletonConstant b 1) else 0) ≤ K := by
    split
    · rw [← ENNReal.ofReal_add hB hsingle]
      exact ENNReal.ofReal_le_ofReal (le_max_right ..)
    · simpa only [add_zero] using hB'
  have hSource (f : CoefficientRgEdge) (v' w' : Fin 2) :
      ‖X.source (j + 1) f v' w'‖ ≤ (1 : ℝ) * G := by
    rw [one_mul]
    exact P.toPrimitive.withUnitSource_source_norm_le_profile k (j + 1) e f v w₀ v' w'
  have hW := P.sourceWick_profileEnv_of_admissible X rfl rfl hP tags hTag hκ hτ hrate hb hc₁ hcΓ hM
    zero_le_one hδ hq hB₀ hsmall hzδ hdegree F j hj hSource
    (fun _ _ => ENNReal.ofReal B) hK ENNReal.ofReal_lt_top hE hE
    (fun _ _ _ => hSingle' _) ⟨hSingle' _, hB'⟩ hUδ hLam
    (fun z => by simpa only [hkeep z] using hOrd z)
    (fun o ho z => by simpa only [hkeep z, hA z] using hPred o ho z) tag
  simp only [hkeep tag, hA tag] at hW
  refine (item5SourceAddressMassAtPin_le_of_occurrenceEnvelope _ _ F (w tag) κ b s t u hW).trans ?_
  have hdiag :
      (if tag then ENNReal.ofReal (2 * lam * (U * δ * E + E))
        else ENNReal.ofReal (2 * lam * (U * δ) * E)) ≤ ENNReal.ofReal (4 * lam * E) := by
    have hUE : U * δ * E ≤ E := mul_le_of_le_one_left hE hUδ
    apply le_trans (b := ENNReal.ofReal (2 * lam * (E + E)))
    · cases tag
      · exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; gcongr; linarith only [hUE, hE])
      · exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (add_le_add hUE le_rfl) (by positivity))
    · exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have htag : (if tag then ENNReal.ofReal (U * q) else 1) ≤ A tag * ENNReal.ofReal U := by
    cases tag
    · simpa [A] using (show 1 ≤ ENNReal.ofReal U from
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hU)
    · simp only [A, ite_true]
      rw [← ENNReal.ofReal_mul hq, mul_comm U q]
  have hCprod :
      ENNReal.ofReal C.toReal * (A tag * grow ^ (m + 1)) =
        ENNReal.ofReal (C.toReal * (if tag then q else 1) * G ^ (m + 1)) := by
    have ha : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
    have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
    unfold A grow
    rw [← ENNReal.ofReal_pow hG, ← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ha)]
  rw [← hCprod, ENNReal.ofReal_toReal hC.ne]
  refine (add_le_add le_rfl (mul_le_mul'
    (mul_le_mul_left htag (grow ^ (m + 1))) (add_le_add hdiag le_rfl))).trans_eq ?_
  change ENNReal.ofReal (item5SourceUnaryCost cΓ b) * (A tag * grow ^ (m + 1) * ENNReal.ofReal B) +
      ((A tag * ENNReal.ofReal U) * grow ^ (m + 1)) * D₁ = C * (A tag * grow ^ (m + 1))
  unfold C
  rw [add_mul]
  ac_rfl

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceWickBranch_childBirth_env_of_admissible_uniform
    {b c₁ cΓ M B₀ Sjet : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (hSjet : 0 ≤ Sjet) :
    let U := max 1 (B₀ + (6 * b ^ 2 + 5 * b ^ 4))
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Sjet →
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
      ∀ tag, Env (fun u (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) =>
        if X.sourceWickMarkKind Y t false (v.1.atAnchor 0) v.2 = .child then
          item5RelativeOccurrenceRow A (T.wick X Y t false m) F (w tag) κ b s
            (infraredScale D.shell (t + 1)) u v else 0)
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  intro U
  let lam := c₁ / cΓ
  let C := (Item5InputComponent.all.card : ℝ) * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + Sjet))
  let V := max (C + 18 * B₀) (18 * B + inheritedSingletonConstant b 1)
  let L := max 1 (max U (max V (B + inheritedSingletonConstant b 1)))
  let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  let cap := ENNReal.ofReal U * (ENNReal.ofReal (4 * lam * V) + ENNReal.ofReal L ^ (m + 3) * S)
  have hS : S < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Env.allocationArity_tsum_lt_top (m + 1))
  have hcap : cap < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hS⟩)
  refine ⟨cap.toReal + 1, by positivity, ?_⟩
  intro AD D hJet P Q k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hPQ hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred A tag
  let H : Hist t := fun u => X.history u.val
  let K : Hist t := fun u => Y.history u.val
  let ζ := 1 + (X.history t).2
  let ξ := 1 + (Y.history t).2
  have hOld : X.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : Y.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  have hSourceOld : X.source t = P₀.source t := ite_eq_right (Nat.lt_irrefl t)
  have hSourceNew : Y.source t = Q₀.source t := ite_eq_left (Nat.lt_succ_self t)
  have hSources : P₀.source t = Q₀.source t := rfl
  obtain ⟨hLocP, hzP, _, _, hShellP⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨hLocQ, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  obtain ⟨ha, hDiff, _, _⟩ := hPQ.2.2.2 t hj
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hζ : (95 / 96 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 97 / 96 := by
    unfold ζ
    rw [hOld]
    exact ratio_norm_bounds (hzP.trans hsmall)
  have hξ : (95 / 96 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 97 / 96 := by
    unfold ξ
    rw [hNew]
    exact ratio_norm_bounds (hzQ.trans hsmall)
  have hζpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ.1
  have hζne := norm_pos_iff.mp hζpos
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ (show 1 ≤ U from le_max_left _ _)).trans hUδ
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hdiv : cΓ' / ‖ζ‖ = cΓ := mul_div_cancel_left₀ cΓ hζpos.ne'
  have hratio : c₁' / cΓ' = lam := mul_div_mul_left _ _ hζpos.ne'
  have hreserve : (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b)) ≤ 1 := by
    rw [hdiv]
    have h := jetKernelOneStep_history_self_reserve _ _ hζ.1 hdegree
    linarith only [h, hdegree]
  have hPair : X.paired t = rescalePairing (P.oldPair t) ζ := by
    have h : X.paired t = P.toPrimitive.paired t := ite_eq_right (Nat.lt_irrefl t)
    rw [h]
    change rescalePairing (P.oldPair t) (1 + (P.history t).2) = _
    rw [show 1 + (P.history t).2 = ζ from congrArg (fun h => 1 + h.2) hOld.symm]
  have hShell : D.item5ShellControl t (X.paired t) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hPair]
    exact D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j
      (by positivity) hrate hShellP) ζ hζne
  have hLocal : birthLocalSize H K ≤ a t := by
    change ‖(Y.history t).1 - (X.history t).1‖ + ‖(Y.history t).2 - (X.history t).2‖ ≤ _
    rw [hOld, hNew, norm_sub_rev (Q.history t).1, norm_sub_rev (Q.history t).2]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hDiff
  have hSmallLocal (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (z : Bool)
      (hz : keep z [some t]) : max ‖(Z.history t).1‖ ‖(Z.history t).2‖ ≤ if z then q else δ := by
    have htag : z = true → some t ∈ tags := by
      intro hz'
      simpa only [List.mem_singleton, exists_eq_left] using hz hz'
    rcases hZ with rfl | rfl
    · rw [hOld]
      cases z
      · exact max_le hLocP (hzP.trans hzδ)
      · have h := hTagsP.2 t hj (htag rfl)
        exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
          ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
    · rw [hNew]
      cases z
      · exact max_le hLocQ (hzQ.trans hzδ)
      · have h := hTagsQ.2 t hj (htag rfl)
        exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
          ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (c.family.words i).length := ⟨0, by rw [c.length i]; omega⟩
  let pred (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (_ : Fin (r + 2)) (z : Bool) (i : Fin (r + 2)) :=
    ENNReal.ofReal ((if z then q else 1) * G ^ (item5AllocationSlots owner i).length * B)
  have hlength {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) (o : ℕ)
      (hl : (item5AllocationSlots owner i).length = o + 1) : o ≤ m := by
    have h := (Finset.single_le_sum (f := fun p => (item5AllocationSlots owner p).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (allocationLength_sum _ _ owner)
    omega
  have hSib (z side : Bool) (o : ℕ) (ho : o ≤ m) :
      Env (item5RelativeOccurrenceRow (Item5ChildRequest.siblingSide (X.addressRemainder t)
        (Y.addressRemainder t) side) (siblingRelativeTransport X Y t side o) F (w z) κ b s s)
        (ENNReal.ofReal ((if z then q else 1) * G ^ (o + 1) * B)) := by
    cases side
    · exact hPred X (Or.inl rfl) z o ho
    · exact hPred Y (Or.inr rfl) z o ho
  have hEnv := sourceWickBranch_childBirth_env_of_predecessorRows (Cs := 1 * G) (Cd := a t * G) P₀ Q₀ j word hw pivot F tags
    hκ hτ (zero_lt_one.trans_le hb) (mul_nonneg hζpos.le hc₁) (mul_pos hζpos hcΓ) hM pred
    hζ.1 hζ.2 hξ.1 hξ.2 (by change ‖(Y.history t).1‖ ≤ 1; rw [hNew]; exact hLocQ.trans hδ₁)
    hreserve hShell
    (by intro f a b; rw [hSourceOld, one_mul]; exact P.toPrimitive.withUnitSource_source_norm_le_profile k t e f v w₀ a b)
    (by intro f a b; rw [hSourceNew, one_mul]; exact Q.toPrimitive.withUnitSource_source_norm_le_profile k t e f v w₀ a b)
    (by intro f a b; rw [hSourceOld, hSourceNew, hSources, sub_self, norm_zero]; exact mul_nonneg ha hG)
    (fun Z hZ z => (hOrd Z hZ z).trans_lt ENNReal.ofReal_lt_top)
    (fun _ _ _ _ _ _ => ENNReal.ofReal_lt_top)
    (by
      intro r owner k z o hl
      simpa only [pred, hl] using hPred X (Or.inl rfl) z o (hlength owner k o hl))
    (by
      intro r owner k z i o hl _
      simpa only [pred, hl] using hSib z (decide (i < k)) o (hlength owner i o hl)) tag
  have harray := birthChildSeries_le_of_history X Y j word hw F tags hb hM zero_le_one ha hδ hq
    hG hB₀ hB (div_nonneg hc₁ hcΓ.le) hUδ hLam hLocal
    (by
      intro Z hZ
      rcases hZ with rfl | rfl
      · exact hζ.2.trans (by norm_num)
      · exact hξ.2.trans (by norm_num)) hSmallLocal hOrd tag
  let act := (if tag then q else 1) * a t * G ^ (m + 1)
  have hact : 0 ≤ act := by
    unfold act
    cases tag <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity
  have hC' : cap ≤ ENNReal.ofReal (cap.toReal + 1) :=
    (le_of_eq (ENNReal.ofReal_toReal hcap.ne).symm).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  have hPrice : ENNReal.ofReal act * cap ≤
      ENNReal.ofReal ((cap.toReal + 1) * (if tag then q else 1) * G ^ (m + 1) * a t) := by
    refine (mul_le_mul_right hC' _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hact]
    congr 1
    unfold act
    ring
  have hCost :
      (Item5InputComponent.all.card : ℝ) * (2 * (6 * b ^ 2 + 5 * b ^ 4) +
        2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) ≤ C := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJet)
      (show 0 ≤ 2 * M * b ^ 2 by positivity))
  have hV : max (_ + 18 * B₀) (18 * B + inheritedSingletonConstant b 1) ≤ V :=
    max_le_max (add_le_add hCost le_rfl) le_rfl
  have hL : max 1 (max U (max _ (B + inheritedSingletonConstant b 1))) ≤ L :=
    max_le_max le_rfl (max_le_max le_rfl (max_le_max hV le_rfl))
  have hCap :
      ENNReal.ofReal U *
        (ENNReal.ofReal (4 * lam * _) + ENNReal.ofReal _ ^ (m + 3) * S) ≤ cap :=
    mul_le_mul_right (add_le_add
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hV (by positivity [div_nonneg hc₁ hcΓ.le])))
      (mul_le_mul_left (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hL) _) _)) _
  have hBound := (harray.trans (mul_le_mul_right hCap _)).trans hPrice
  dsimp only at hEnv
  rw [hratio] at hEnv
  with_reducible exact hEnv.of_le (fun _ _ => le_rfl) hBound

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceWickCovariance_positive_env_of_admissible_uniform
    {b c₁ cΓ M B₀ : ℝ} (hb : 1 ≤ b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + (6 * b ^ 2 + 5 * b ^ 4)))
    ∀ (m : ℕ) (B : Bool → ℕ → ℝ) (K : ℝ), 1 ≤ K →
    (∀ a o, o ≤ m → 0 ≤ B a o) →
    (∀ a o, o ≤ m → (Item5InputComponent.all.card : ℝ) *
      (B a o + if a then 0 else Item5BranchPlacementLabel.inheritedSingletonConstant b 1) ≤ K) →
    ∃ C : ℝ, 0 < C ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    ∀ (X Y : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ) (hj : j + 1 ≤ J)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
      (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
      (hUδ : U * δ ≤ 1) (hLam : c₁ / cΓ * (U * δ) ≤ 1)
      (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
      (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J)
      (hTags : Y.OrdinaryEndpointBudget κWide bWide J tags q),
      let t := j + 1
      let s := infraredScale D.shell t
      let g := item5UnitProfile k t
      let P₀ := X.toPrimitive.withUnitSource k e v w₀
      let Q₀ := Y.toPrimitive.withUnitSource k e v w₀
      let old := P₀.replaceBefore Q₀ t
      let new := P₀.replaceBefore Q₀ (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let P := new.addressRemainder t
      let T := D.item5PositiveAddressTransport
      (∀ tag, Item5OrdinaryRow.mass (fun p => (P p.slot).cutoffMass F (w tag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ tag o, o ≤ m → Env (item5RelativeOccurrenceRow P (T.remainder new t o) F (w tag) κ b s s)
        (ENNReal.ofReal ((if tag then q else 1) * g ^ (o + 1) * B tag o))) →
      let A := old.sourceWickAddresses new t false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new t false (v.1.atAnchor 0) v.2 ≠ .child
      ∀ tag, Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (T.wick old new t false m) F (w tag) κ b s (infraredScale D.shell (t + 1)) u v else 0)
        (ENNReal.ofReal (C * (if tag then q else 1) * g ^ (m + 1) * a t)) := by
  intro U m B K hK hB hKB
  obtain ⟨C₀, hC₀, hcount⟩ :=
    Item5BranchPlacementLabel.sourceWickCovariance_positive_env_of_primitiveBounds hb hΓ hdegree
  let S := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)
  have hS : S < ⊤ := item5_covarianceBirth_allocationConstant_lt_top (m + 1)
  let L := C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1) * S.toReal
  let C := U * (193 / 96 : ℝ) * K ^ (m + 1) * L + 1
  have hU : 1 ≤ U := le_max_left ..
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hL : 0 ≤ L := by unfold L; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro AD D X Y k e v w₀ j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hX hY hXY hTags t s g P₀ Q₀ old new keep w P T hOrd hPred A covariance tag
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  have hrate₀ : 0 ≤ rate := mul_nonneg (add_nonneg hκ hτ) (Real.sqrt_nonneg _)
  obtain ⟨hsX, hsY, hrel, hζX, hζY, ha, hratio, hprice⟩ :=
    X.covarianceBirth_ratioPrice_le_of_admissible Y hX hY hXY hsmall hj
  obtain ⟨hloc, hr, _, _, _⟩ := hY.2.2.2.2.2.2 t hj
  have hδ₁ : δ ≤ 1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hU hδ : δ ≤ U * δ).trans hUδ
  have hlocal (tag : Bool) (ht : tag = true → some t ∈ tags) :
      max ‖(Y.history t).1‖ ‖(Y.history t).2‖ ≤ if tag then q else δ := by
    cases tag with
    | false => exact max_le hloc (hr.trans hzδ)
    | true =>
      have h := hTags.2 t hj (ht rfl)
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hword : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hg : 0 ≤ g := by unfold g item5UnitProfile memory; split <;> positivity
  let X' : Item5PrescribedExpansion D := ⟨P₀.toItem5Expansion, X.oldPair, X.outgoing⟩
  let Y' : Item5PrescribedExpansion D := ⟨Q₀.toItem5Expansion, Y.oldPair, Y.outgoing⟩
  have hsrc (f : CoefficientRgEdge) (a b : Fin 2) : ‖Y'.source t f a b‖ ≤ 1 * g := by
    rw [one_mul]
    exact Y.toPrimitive.withUnitSource_source_norm_le_profile k t e f v w₀ a b
  have hZ := hcount X' Y' j m word hword pivot F tags hκ hτ
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsX)
    (D.item5ShellControl_positive_lowerRate j hrate₀ hrate hsY) (hrel.lowerRate hrate)
    hζX hζY ha h₁ hM ((le_max_left ..).trans hratio) ((le_max_right ..).trans hratio)
    hprice (ratio_norm_bounds (hr.trans hsmall)).1 zero_le_one hg hδ hq hB₀
    hsrc ((max_le hloc (hr.trans hzδ)).trans hδ₁) hlocal B hB hK hKB tag hUδ hLam hOrd hPred
  refine hZ.of_le (fun _ _ => le_rfl) ?_
  have htag : 0 ≤ (if tag then U * q else 1) := by split <;> positivity
  rw [hword]
  change ENNReal.ofReal (if tag then U * q else 1) * ENNReal.ofReal ((193 / 96) * a t) *
    (ENNReal.ofReal (K * g) ^ (m + 1) *
      (ENNReal.ofReal (C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1)) * S)) ≤ _
  rw [← ENNReal.ofReal_toReal hS.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * _),
    ← ENNReal.ofReal_pow (mul_nonneg hK₀ hg), ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hK₀ hg) _),
    ← ENNReal.ofReal_mul htag, ← ENNReal.ofReal_mul (mul_nonneg htag (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  change (if tag then U * q else 1) * ((193 / 96) * a t) * ((K * g) ^ (m + 1) * L) ≤ _
  have htagle : (if tag then U * q else 1) ≤ U * (if tag then q else 1) := by
    cases tag with
    | false => simpa using hU
    | true => exact le_rfl
  have hqtag : 0 ≤ (if tag then q else 1) := by split <;> positivity
  calc
    _ ≤ (U * (if tag then q else 1)) * ((193 / 96) * a t) * ((K * g) ^ (m + 1) * L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htagle (by positivity)) (by positivity)
    _ = (C - 1) * (if tag then q else 1) * g ^ (m + 1) * a t := by
      rw [mul_pow]
      unfold C
      ring
    _ ≤ C * (if tag then q else 1) * g ^ (m + 1) * a t := by gcongr; linarith

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceWickBranch_birth_env_of_admissible_uniform
    {b c₁ cΓ M B₀ Sjet : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (hSjet : 0 ≤ Sjet) :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Sjet →
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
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
  obtain ⟨Cchild, hCchild, hChild⟩ :=
    unitSourceWickBranch_childBirth_env_of_admissible_uniform hb hc₁ hcΓ hM hB₀ hdegree m B hB hSjet
  let K := max 1 ((Item5InputComponent.all.card : ℝ) * (B + inheritedSingletonConstant b 1))
  have hSingleton : 0 ≤ inheritedSingletonConstant b 1 := by unfold inheritedSingletonConstant; positivity
  have hK (z : Bool) : (Item5InputComponent.all.card : ℝ) *
      (B + if z then 0 else inheritedSingletonConstant b 1) ≤ K := by
    apply le_trans _ (le_max_right _ _)
    cases z
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hSingleton) (Nat.cast_nonneg _)
  obtain ⟨Ccov, hCcov, hCov⟩ := unitSourceWickCovariance_positive_env_of_admissible_uniform hb hc₁ hcΓ hM hB₀
    hdegree m (fun _ _ => B) K (le_max_left _ _) (fun _ _ _ => hB) (fun z _ _ => hK z)
  refine ⟨Cchild + Ccov, add_pos hCchild hCcov, ?_⟩
  intro AD D hJet U P Q k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hPQ hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred A tag
  have hU : max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M) ≤ U := by
    apply max_le_max le_rfl
    have hcard : (1 : ℝ) ≤ (Item5InputComponent.all.card : ℝ) := by
      exact_mod_cast (Finset.one_le_card.mpr ⟨Item5InputComponent.regular, by simp [Item5InputComponent.all]⟩)
    exact le_mul_of_one_le_left (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hcard
  have hδ' := mul_le_mul_of_nonneg_right hU hδ
  have h₁ := hChild AD hJet P Q k e v w₀ j J F tags hj hκ hτ hrate hδ hq hsmall hzδ
    (hδ'.trans hUδ) ((mul_le_mul_of_nonneg_left hδ' (div_nonneg hc₁ hcΓ.le)).trans hLam)
    hP hQ hPQ hTagsP hTagsQ hOrd hPred tag
  have h₂ := hCov AD P Q k e v w₀ j J hj F tags hκ hτ hrate hδ hq hsmall hzδ hUδ hLam hP hQ hPQ hTagsQ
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

/-- The cutoff bound has a constant chosen before the chart. -/
theorem unitSourceWick_positiveBirth_env_of_admissible_uniform
    {b c₁ cΓ M B₀ Sjet : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) (hSjet : 0 ≤ Sjet) :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Sjet →
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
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
      ∀ unary tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y t unary)
        (T.wick X Y t unary m) F (w tag) κ b s (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  obtain ⟨Cb, hCb, hBranch⟩ :=
    unitSourceWickBranch_birth_env_of_admissible_uniform hb hc₁ hcΓ hM hB₀ hdegree m B hB hSjet
  let R := (2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)
  let S := 32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let Cu := (18 * R + (193 / 96) * S) * B
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant :=
    zero_le_one.trans (by simpa using jetKernelOneStep_le_self_constant 0)
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hCu : 0 ≤ Cu := by unfold Cu; positivity
  refine ⟨Cb + Cu, add_pos_of_pos_of_nonneg hCb hCu, ?_⟩
  intro AD D hJet U P Q k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hPQ hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred unary tag
  have ha : 0 ≤ a t := (hPQ.2.2.2 t hj).1
  have hact : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hscale (x y : ℝ) (hxy : x ≤ y) :
      ENNReal.ofReal (x * (if tag then q else 1) * G ^ (m + 1) * a t) ≤
        ENNReal.ofReal (y * (if tag then q else 1) * G ^ (m + 1) * a t) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hact) (pow_nonneg hG _)) ha)
  cases unary with
  | false =>
    exact (hBranch AD hJet P Q k e v w₀ j J F tags hj hκ hτ hrate hδ hq hsmall hzδ hUδ hLam hP hQ hPQ
      hTagsP hTagsQ hOrd hPred tag).of_le (fun _ _ => le_rfl) (hscale _ _ (le_add_of_nonneg_right hCu))
  | true =>
    have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := Real.le_sqrt_of_sq_le
      (by simpa only [one_pow] using (Real.le_sqrt_of_sq_le (by norm_num) : (1 : ℝ) ≤ Real.sqrt 2))
    have hκWide : κ ≤ κWide := (le_add_of_nonneg_right hτ).trans
      ((le_mul_of_one_le_right (add_nonneg hκ hτ) hroot).trans hrate)
    let B' (_ : Bool) := ENNReal.ofReal (G ^ (m + 1) * B)
    have hpred (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (z : Bool) :
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t m) F (w z) κ b s s)
          ((if z then ENNReal.ofReal q else 1) * B' z) := by
      refine (hPred Z hZ z m le_rfl).of_le (fun _ _ => le_rfl) (le_of_eq ?_)
      cases z
      · simp [B']
      · rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, ENNReal.ofReal_mul hq]
    have h := unitSourceWickUnary_birth_env_of_admissible P Q k e v w₀ t m J hj F τ tags hκ hκWide
      (zero_lt_one.trans_le hb) hcΓ hM hdegree hsmall hP hQ hPQ (ENNReal.ofReal q) B' B'
      (hpred X (Or.inl rfl)) (hpred Y (Or.inr rfl)) tag
    refine h.of_le (fun _ _ => le_rfl) ?_
    apply le_trans (b := ENNReal.ofReal (Cu * (if tag then q else 1) * G ^ (m + 1) * a t))
    swap
    · exact hscale _ _ (le_add_of_nonneg_left hCb.le)
    let act := (if tag then q else 1 : ℝ)
    have he : (if tag then ENNReal.ofReal q else 1) = ENNReal.ofReal act := by
      cases tag <;> simp [act]
    change (if tag then ENNReal.ofReal q else 1) *
      (ENNReal.ofReal (18 * a t) * ENNReal.ofReal R * B' tag +
        ENNReal.ofReal ((193 / 96) * a t) * ENNReal.ofReal S * B' tag) ≤ _
    rw [he, mul_assoc (ENNReal.ofReal (18 * a t)), mul_assoc (ENNReal.ofReal ((193 / 96) * a t))]
    unfold B'
    rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul hS,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18 * a t),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (193 / 96) * a t),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hact]
    apply le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold Cu
    ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
