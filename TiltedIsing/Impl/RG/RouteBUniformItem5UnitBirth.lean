-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FixedSourceBirthTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCovarianceProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialMarkedProfileSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileInherited
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfilePositiveBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileWickBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileZeroBirth
public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSeeds

import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCarryEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimInduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialChildZero
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible

/-! # Uniform trim prices at the births of fixed-edge Item 5 marks -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (inheritedSingletonConstant siblingRelativeTransport
  emptyBirthPredecessorRows sourceWickBranch_initialEndpoint_env_of_relativeEnvelopes
  sourceWickCovariance_zero_env_of_relativeEnvelopes sourceWickBranch_initialBirthChild_env_zero)

namespace Item5PrimitivePrefix

/-- With a common source table at the switched shell, the carry
at a primitive birth is entirely charged to the change of the ratio.
The old-side cap, unary cap, and branch cap all use the original cutoff
and the same segment weight. This includes a common source inserted at
the variation birth shell. -/
theorem physical_addressRemainderChange_fixedSourceBirth_env_of_wick :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ (P Q : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
        (b τ : ℝ) (keep : List (Option ℕ) → Prop) {a : ℝ},
        0 < b → D.sampler.Valid D.shell (j + 1) →
        ‖(P.history j).2‖ ≤ 1 / 96 → ‖(Q.history j).2‖ ≤ 1 / 96 →
        ‖(Q.history j).2 - (P.history j).2‖ ≤ a →
        P.source j = Q.source j →
        let X := P.replaceBefore Q j
        let Y := P.replaceBefore Q (j + 1)
        let s := infraredScale D.shell j
        let t := infraredScale D.shell (j + 1)
        let T := D.item5PositiveAddressTransport
        let w := Item5AddressFamily.allSegmentsWeight D τ keep
        ∀ pred unary branch : ENNReal,
          Env (item5RelativeOccurrenceRow (X.addressRemainder j)
            (T.remainder X j m) F w κ b s s) pred →
          Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
            (T.wick X Y j true m) F w κ b s t) unary →
          Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
            (T.wick X Y j false m) F w κ b s t) branch →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
            (T.marked X Y (j + 1) m) F w κ b t t)
            (K * (ENNReal.ofReal (3 * a) * pred + (unary + branch))) := by
  obtain ⟨cap, hcap, trim⟩ := physical_addressRemainderChange_canonicalTrim_env_of_valid
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨K, hK, hK₁, trim⟩ := trim κ hκ hκcap
  refine ⟨K, hK, hK₁, ?_⟩
  intro AD D P Q j m F b τ keep a hb hv hP hQ hδ hSource X Y s t T w pred unary branch hPred hU hB
  have hXH : X.history j = P.history j := by simp only [X, replaceBefore, lt_irrefl, ite_false]
  have hYH : Y.history j = Q.history j := by simp only [Y, replaceBefore, Nat.lt_succ_self, ite_true]
  have hXY : Y.source j = X.source j := by
    simp only [X, Y, replaceBefore, lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, hSource]
  obtain ⟨hX₀, hIX⟩ := Item5PrescribedExpansion.birth_inverse_bounds (X.history j).2 (by rw [hXH]; exact hP)
  obtain ⟨hY₀, hIY⟩ := Item5PrescribedExpansion.birth_inverse_bounds (Y.history j).2 (by rw [hYH]; exact hQ)
  have hΓ (e : CoefficientRgEdge) (v w : Fin 2) : ‖Y.source j e v w - X.source j e v w‖ ≤ 0 := by
    rw [hXY, sub_self, norm_zero]
  let carry := ENNReal.ofReal (3 * a) * pred
  have hCarry : Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
      (X.markedFieldPartTransport Y j false m) F w κ b s t) carry := by
    refine (markedFieldCarry_birth_env_of_predecessor P Q j m
      F τ keep hb.le pred hX₀ hY₀ hIX hIY hΓ hPred).of_le (fun _ _ => le_rfl) ?_
    simp only [mul_zero, ENNReal.ofReal_zero, ite_self, add_zero]
    have hRatio : ‖(Y.history j).2 - (X.history j).2‖ ≤ a := by rwa [hYH, hXH]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio (by norm_num))) _
  exact trim AD X Y j hv F m b τ keep hb (carry + (unary + branch))
    (X.markedTrimInput_env_of_arityEnvelopes_and_carry Y j m F w κ b carry unary branch hCarry hU hB)

end Item5PrimitivePrefix

namespace Item5PrescribedExpansion

/-- The endpoint-switch seed at depth one keeps the fixed-edge unit
profile, the activity of the ordinary endpoint change, and the tag of
any other required ordinary endpoint. -/
theorem physical_unitSourceRemainder_endpointSeed_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        (J : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        D.sampler.Valid D.shell 1 →
        0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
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
        ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y 1)
          (D.item5PositiveAddressTransport.marked X Y 1 0) F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b t t)
          (C * (if tag then ENNReal.ofReal q else 1) *
            (ENNReal.ofReal (aIn * memory (1 / 2) 1 0) * ENNReal.ofReal (item5UnitProfile k 1))) := by
  obtain ⟨cap, hcap, trim⟩ := Item5PrimitivePrefix.physical_addressRemainderChange_canonicalTrim_env_of_valid
  refine ⟨cap, hcap, fun κ hκ hκcap b c₁ cΓ M hb hc₁ hcΓ hM hdegree => ?_⟩
  obtain ⟨K, hK, _, trim⟩ := trim κ hκ hκcap
  let L := item5SourceAllocationCount (c₁ / cΓ) 0
  let S := inheritedSingletonConstant b 1
  let m₀ := memory (1 / 2) 1 0
  let r := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hm₀ : 0 < m₀ := by unfold m₀ memory; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  refine ⟨K * L * ENNReal.ofReal (S * r * m₀⁻¹),
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK) (item5SourceAllocationCount_lt_top _ _))
      ENNReal.ofReal_lt_top, ?_⟩
  intro AD D P Q k e v w J F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hv hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hQ hDiff hPT hQT X Y t keep tag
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
    (G := G) ENNReal.ofReal_lt_top hκ.le hτ (zero_lt_one.trans_le hb) hwide hc₁ hcΓ hM
    hδ hδ₁ hsmall hz hBranchReserve hBranchControl hOrd hTag hOrdDiff hMark hSide tag
  have hκWide : κ ≤ κWide := by linarith
  have hUnaryReserve : 1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hUnary := X.sourceWickUnary_env_of_shellControl Y 0 0 hκ.le (zero_lt_one.trans_le hb) F τ
    (keep tag) rfl rfl rfl (S₀.lowerRate hκ.le hκWide) rfl (by rw [hz, add_zero]; exact one_ne_zero)
    hUnaryReserve (hMark 0 tag)
  have hCarry := X.initialCarry_env_of_predecessor Y rfl rfl hz 0 F (weight tag) κ b
    (zero_le_one.trans hb) (hMark 0 tag)
  have hField := X.markedTrimInput_env_of_arityEnvelopes_and_carry Y 0 0 F (weight tag) κ b _ _ _
    hCarry hUnary hBranch
  have h := trim AD X Y 0 hv F 0 b τ (keep tag) (zero_lt_one.trans_le hb) _ hField
  refine h.of_le (fun _ _ => le_rfl) ?_
  have hg₀ : 0 ≤ item5UnitProfile k 0 := by unfold item5UnitProfile memory; split <;> positivity
  have hc : item5UnitProfile k 0 ≤ r * item5UnitProfile k 1 := by
    have hr₀ : 0 < r := by unfold r; positivity
    have he : r * (2 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 := by
      unfold r
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    rw [item5UnitProfile_succ k 0, mul_add, ← mul_assoc, he, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hr₀.le (by split <;> norm_num))
  simp only [mul_zero, zero_add, List.length_nil, pow_one]
  change K * ((if tag then ENNReal.ofReal q else 1) * (ENNReal.ofReal aIn * G) * L) ≤ _
  have hfactor : ENNReal.ofReal aIn * G ≤ ENNReal.ofReal (S * r * m₀⁻¹) *
      (ENNReal.ofReal (aIn * m₀) * ENNReal.ofReal (item5UnitProfile k 1)) := by
    unfold G
    rw [← ENNReal.ofReal_mul hDiff.1, ← ENNReal.ofReal_mul (mul_nonneg hDiff.1 hm₀.le),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ aIn * (S * (r * item5UnitProfile k 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hS) hDiff.1
      _ = _ := by field_simp [hm₀.ne']
  let act := if tag then ENNReal.ofReal q else 1
  calc
    _ ≤ K * (act * (ENNReal.ofReal (S * r * m₀⁻¹) *
          (ENNReal.ofReal (aIn * m₀) * ENNReal.ofReal (item5UnitProfile k 1))) * L) :=
      mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hfactor act) L) K
    _ = _ := by unfold act m₀; ac_rfl

end Item5PrescribedExpansion

namespace Item5PrescribedExpansion

/-- At the primitive switch at zero, the marked source coefficient is
unchanged and the source profile weights the remaining variations. Both
Wick sectors and the sampler trim use the common original cutoff. -/
theorem physical_unitSourceRemainder_zeroBirth_env_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
      ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        (J : ℕ) (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        D.sampler.Valid D.shell 1 →
        0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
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
        ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y 1)
          (D.item5PositiveAddressTransport.marked X Y 1 0) F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
          (C * (if tag then ENNReal.ofReal q else 1) *
            ENNReal.ofReal (a 0 * item5UnitProfile k 0)) := by
  obtain ⟨cap, hcap, trim⟩ := Item5PrimitivePrefix.physical_addressRemainderChange_fixedSourceBirth_env_of_wick
  refine ⟨cap, hcap, fun κ hκ hκcap b c₁ cΓ M hb hc₁ hcΓ hM hdegree => ?_⟩
  obtain ⟨K, hK, _, trim⟩ := trim κ hκ hκcap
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
  refine ⟨K * (ENNReal.ofReal W + ENNReal.ofReal (C * S)),
    ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩), ?_⟩
  intro AD D P Q k e v w J F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a hv hτ hwide hrate hbb
    hδ hq hz hδ₁ hsmall hP hQ hDiff hTag P₀ Q₀ X Y t keep tag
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
  have hcov := branch P' Q' F tags hκ.le hτ hwide hδ hq ha (mul_nonneg hS hg) hδ₁ hsmall
    (KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
      (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2)
    (KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
      (hQ.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2)
    (hrel.lowerRate hrate) hP.1 hQ.1
    ((joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hQ.2.1)
    (fun h => (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hTag.1 h)) (hPred 1) tag
  have hChild := sourceWickBranch_initialBirthChild_env_zero P₀ Q₀ hP.1 hQ.1 0 F hκ.le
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
    F τ tags hκ.le hκWide (zero_lt_one.trans_le hb) hcΓ hM hdegree hz hP hQ hDiff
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
  have h := trim AD P₀ Q₀ 0 0 F b τ (keep tag) (zero_lt_one.trans_le hb) hv
    (by change ‖(P.history 0).2‖ ≤ _; rw [hP.1, norm_zero]; norm_num)
    (by change ‖(Q.history 0).2‖ ≤ _; rw [hQ.1, norm_zero]; norm_num)
    (a := 0) (by change ‖(Q.history 0).2 - (P.history 0).2‖ ≤ _; rw [hQ.1, hP.1, sub_self, norm_zero])
    rfl _ _ _ (hPred 0 0 tag) hUnary' hBranch
  refine h.of_le (fun _ _ => le_rfl) ?_
  simp only [mul_zero, zero_mul, ENNReal.ofReal_zero, zero_add]
  exact le_of_eq (by ring)

end Item5PrescribedExpansion

namespace Item5PrescribedExpansion

/-- A positive primitive switch acting on the fixed unit is bounded at
the outgoing remainder by the current unit profile and the primitive
activity. The same bound applies at coincidence of the unit and
primitive birth shells. -/
theorem physical_unitSourceRemainder_positiveBirth_env_of_admissible
    :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    ∀ {b c₁ cΓ M B₀ : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ B₀ →
    4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ},
      j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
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
      ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (t + 1))
        (T.marked X Y (t + 1) m) F (w tag) κ b (infraredScale D.shell (t + 1))
        (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  obtain ⟨κ₀, hκ₀, hBirth⟩ := Item5PrimitivePrefix.physical_addressRemainderChange_fixedSourceBirth_env_of_wick
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨K, hK, hK₁, hBirth⟩ := hBirth κ hκ hκle
  intro AD D b c₁ cΓ M B₀ hb hc₁ hcΓ hM hB₀ hdegree U m B hB
  obtain ⟨Cw, hCw, hWick⟩ :=
    unitSourceWick_positiveBirth_env_of_admissible (D := D) hb hc₁ hcΓ hM hB₀ hdegree m B hB
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hK₁)) hK
  refine ⟨K.toReal * (3 * B + (Cw + Cw)), mul_pos hKpos (by positivity), ?_⟩
  intro P Q k e v w₀ j J F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hv hτ hrate hδ hq hz hzδ
    hUδ hLam hP hQ hDiff hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred tag
  have hW := hWick P Q k e v w₀ j J F tags hj hκ.le hτ hrate hδ hq hz hzδ hUδ hLam hP hQ
    hDiff hTagsP hTagsQ hOrd hPred
  have hCosts := (hDiff.2.2.2 t hj).2.1
  have hRatioCost : ‖(Q.history t).2 - (P.history t).2‖ ≤ a t := by
    rw [norm_sub_rev]
    linarith [hCosts, norm_nonneg ((P.history t).1 - (Q.history t).1), norm_nonneg (P.outgoing t - Q.outgoing t)]
  have h := hBirth AD P₀ Q₀ t m F b τ (keep tag) (zero_lt_one.trans_le hb) hv
    ((hP.2.2.2.2.2.2 t hj).2.1.trans hz) ((hQ.2.2.2.2.2.2 t hj).2.1.trans hz)
    hRatioCost rfl _ _ _ (hPred X (Or.inl rfl) tag m le_rfl) (hW true tag) (hW false tag)
  refine h.of_le (fun _ _ => le_rfl) ?_
  let act := (if tag then q else 1 : ℝ) * G ^ (m + 1)
  have ha := (hDiff.2.2.2 t hj).1
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hact : 0 ≤ act := mul_nonneg (by cases tag <;> simp [hq]) (pow_nonneg hG _)
  have hRatio :
      ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) =
        ENNReal.ofReal ((3 * B) * act * a t) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  have hWickSum :
      ENNReal.ofReal (Cw * (if tag then q else 1) * G ^ (m + 1) * a t) +
        ENNReal.ofReal (Cw * (if tag then q else 1) * G ^ (m + 1) * a t) =
      ENNReal.ofReal ((Cw + Cw) * act * a t) := by
    have he : Cw * (if tag then q else 1) * G ^ (m + 1) = Cw * act :=
      mul_assoc _ _ _
    rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  change K * (ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) + _) ≤ _
  rw [hRatio, hWickSum]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  nth_rw 1 [← ENNReal.ofReal_toReal hK]
  rw [← ENNReal.ofReal_mul hKpos.le]
  apply le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold act
  ring

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
