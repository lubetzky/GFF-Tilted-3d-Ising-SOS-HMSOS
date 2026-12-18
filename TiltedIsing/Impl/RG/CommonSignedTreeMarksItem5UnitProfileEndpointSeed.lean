-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialMarkedProfileSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileInherited

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialCarryEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedFieldEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimInduction
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # The initial ordinary endpoint mark with a fixed-edge source -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (sourceWickBranch_initialEndpoint_env_of_relativeEnvelopes
  siblingRelativeTransport inheritedSingletonConstant)

private theorem unitSource_initialSourceEnv_of_profile {D : KernelChart} (P : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) {κ κWide τ b : ℝ}
    (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (o : ℕ) (tag : Bool) :
    let X := P.withUnitSource k e v w
    let s := infraredScale D.shell 0
    let keep (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let G := ENNReal.ofReal (inheritedSingletonConstant b 1 * item5UnitProfile k 0)
    Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) (if tag then 0 else G ^ (o + 1)) := by
  intro X s keep G
  cases o with
  | zero =>
    refine (P.withUnitSource_initialSourceOccurrence_env k e v w hb hτ hwide F keep).of_le
      (fun _ _ => le_rfl) ?_
    cases tag
    · simp only [keep, Bool.false_eq_true, false_implies, ite_true, ite_false, zero_add, pow_one]
      rw [show (if k = 0 then 1 else 0 : ℝ) = item5UnitProfile k 0 by
        by_cases hk : k = 0 <;> simp [hk, item5UnitProfile, memory]]
      unfold G inheritedSingletonConstant
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_nonneg (show 0 ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ) *
        (3 * (b ^ 2 / 2)) by positivity) (show 0 ≤ item5UnitProfile k 0 by
          unfold item5UnitProfile memory; split <;> positivity)]
    · simp [keep]
  | succ o =>
    refine ⟨fun _ => 0, ?_, by simp⟩
    rintro u ⟨r, i⟩
    apply le_of_eq
    apply relativeOccurrenceRow_eq_zero_of_cutoffMass
    let p := r.atAnchor u
    have hp : p.word.length = o + 2 := List.length_ofFn
    have hw : p.word ≠ [] := by
      intro h
      rw [h, List.length_nil] at hp
      omega
    change (X.addressRemainder 0 p).cutoffMass F _ = 0
    rw [Item5PrimitivePrefix.addressRemainder, ite_eq_right hw]
    have hread : p.read (⟨X.ordinary, X.initial⟩ : Item5CenteredState D) = 0 := by
      cases h : p.word with
      | nil => exact (hw h).elim
      | cons f fs =>
        have hfs : fs ≠ [] := by
          intro hs
          rw [h, hs] at hp
          simp at hp
        simp [Item5RemainderSlot.read, h, Item5CenteredState.remainder, X,
          Item5PrimitivePrefix.withUnitSource, hfs]
    simp only [hread, Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks,
      Item5AddressFamily.single, enorm_zero, zero_mul, Finset.sum_const_zero]

/-- The endpoint-switch seed at depth one keeps the fixed-edge unit
profile, the activity of the ordinary endpoint change, and the tag of
any other required ordinary endpoint. -/
theorem unitSourceRemainder_endpointSeed_of_admissible (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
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
  obtain ⟨cap, hcap, trim⟩ := Item5PrimitivePrefix.addressRemainderChange_canonicalTrim_env_of_valid D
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
  intro P Q k e v w J F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a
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
  have h := trim X Y 0 hv F 0 b τ (keep tag) (zero_lt_one.trans_le hb) _ hField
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

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
