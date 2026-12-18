-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # The initial ordinary endpoint mark with a fixed-edge source -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (sourceWickBranch_initialEndpoint_env_of_relativeEnvelopes
  siblingRelativeTransport inheritedSingletonConstant)

/-- The shell-zero endpoint switch bounds the untrimmed unit numerator.
The fixed source does not change, and the ordinary variation and endpoint
tag are priced before multiplication by the outgoing reciprocal. -/
theorem unitSourceFieldMarksAtPin_endpoint_le_of_admissible (D : KernelChart) :
    ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ENNReal, C < ⊤ ∧
      ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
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
  intro P Q k e v w J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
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

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
