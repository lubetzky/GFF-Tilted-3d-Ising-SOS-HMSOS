-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileAllDepth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveInheritedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitChronological
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport
import Mathlib.Tactic

/-! # Inherited unit numerator on a positive shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5BranchPlacementLabel (inheritedSingletonConstant siblingRelativeTransport
  unitSourceWickBranch_env_of_predecessorBounds)

/-- The inherited unit numerator combines the two complete Wick arity
sectors before the sampler trim. Its activity and unit profile remain
common factors, even at zero activity or before the unit birth. -/
theorem unitSourceFieldMarksAtPin_inherited_le_of_predecessorBounds (D : KernelChart) :
    ∀ (P Q : Item5PrimitivePrefix D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (j : ℕ) (birth : Option ℕ) (_hbirth : ∀ a, birth = some a → a < j + 1)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ τ b c₁ cΓ M δ δOrd q E ET D₀ D₁ : ℝ} {K d qOrd : ENNReal},
      0 ≤ κ → 0 ≤ τ → 1 ≤ b →
      0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ δOrd → δOrd ≤ 1 →
      0 ≤ E → 0 ≤ ET → (c₁ / cΓ) * δOrd ≤ 1 →
      1 ≤ K → K < ⊤ → d < ⊤ → qOrd < ⊤ →
      ∀ (ordinaryMark side : Bool → ENNReal),
      (∀ tag, ordinaryMark tag ≤ K) →
      (∀ tag, side tag +
        (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b 1)) ≤ K) →
      let X₀ := P.withUnitSource k e v w
      let Y₀ := Q.withUnitSource k e v w
      let X := birth.elim X₀ (X₀.replaceBefore Y₀)
      let Y := X₀.replaceBefore Y₀ (birth.elim 0 Nat.succ)
      let s := infraredScale D.shell (j + 1)
      let t := infraredScale D.shell (j + 2)
      let ζ := 1 + (X.history (j + 1)).2
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ a ∈ ts, a ∈ tags
      let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let activity (tag : Bool) := if tag then qOrd else 1
      let g := ENNReal.ofReal (item5UnitProfile k (j + 1))
      let C := D.item5OrdinaryBranchLocalConstant b M
      let branchCost (tag : Bool) :=
        (if tag then ENNReal.ofReal (2 * (c₁ / cΓ) * (δOrd * ET + E))
          else ENNReal.ofReal (2 * (c₁ / cΓ) * δOrd * E)) +
        K ^ 3 * item5SourceAllocationCount (c₁ / cΓ) 0
      ∀ (oldPair : JetKernelOneStepPairingData D.p),
      JetKernelTreeShellControl oldPair κ s D₀ D₁ →
      X.paired (j + 1) = rescalePairing oldPair ζ →
      ζ ≠ 0 → ‖ζ‖ ≤ 2 →
      1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt D₁ / b ≤ 4 / 5 →
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
      D.item5ShellControl (j + 1) (X.paired (j + 1))
        ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M →
      max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ 1 →
      (∀ tag, keep tag [some (j + 1)] →
        max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ if tag then q else δ) →
      (∀ (r : ℕ) (i : Fin (r + 2)) tag,
        Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) i i) κ b s s ≤
          d * activity tag * ordinaryMark tag) →
      (∀ (r : ℕ) (i p : Fin (r + 2)), p ≠ i → ∀ tag,
        Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep tag) i p) κ b s s +
          ENNReal.ofReal (C * (if tag then q else δ)) ≤
            if tag then qOrd else ENNReal.ofReal δOrd) →
      (∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
          (D.item5PositiveAddressTransport.marked X Y (j + 1) 0) F (weight tag) κ b s s)
        (d * activity tag * g * ENNReal.ofReal (if tag then ET else E))) →
      (∀ tag z, Env (item5RelativeOccurrenceRow
          (Item5ChildRequest.siblingSide (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) z)
          (siblingRelativeTransport X Y (j + 1) z 0) F (weight tag) κ b s s)
        (activity tag * g * side tag)) →
      ∀ tag u, item5SourceAddressMassAtPin
        (fun p => (X.addressFieldMarks Y (j + 1) p (X.addressRemainder (j + 1))
          (Y.addressRemainder (j + 1)) (X.addressRemainderChange Y (j + 1))).cutoffMass F (weight tag))
        κ b s t 0 u ≤
        activity tag * (d * g) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost D₁ b) *
            ENNReal.ofReal (if tag then ET else E) + branchCost tag) := by
  intro P Q k e v w j birth hbirth F tags κ τ b c₁ cΓ M δ δOrd q E ET D₀ D₁ K d qOrd
    hκ hτ hb hc₁ hcΓ hM hδOrd hδ₁ hE hET hsmall hK hKfin hd hqOrd
    ordinaryMark side hOrdMark hSide X₀ Y₀ X Y s t ζ keep weight activity g C branchCost
    oldPair S hp hζ hζhi hUnaryReserve hBranchReserve hShell hHistory hLocal hOrd hOrdSide
    hMarked hSibling tag u
  obtain ⟨hH, hSource, hPair⟩ := X₀.inheritedCursors_current Y₀ (j + 1) birth hbirth
  have hUnary := X.sourceWickUnary_env_of_shellControl Y (j + 1) 0 hκ (zero_lt_one.trans_le hb)
    F τ (keep tag) hH hSource hPair S hp hζ hUnaryReserve (hMarked tag)
  have hBranch := unitSourceWickBranch_env_of_predecessorBounds P Q k e v w j birth hbirth F tags
    hκ hτ hb hc₁ hcΓ hM hδOrd hδ₁ hE hET hsmall hK hKfin hqOrd hd
    ordinaryMark side hOrdMark hSide hζ hζhi hBranchReserve hShell hHistory hLocal
    hOrd hOrdSide hMarked hSibling tag
  let cap (unary : Bool) :=
    if unary then ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost D₁ b) *
      (d * activity tag * g * ENNReal.ofReal (if tag then ET else E))
    else activity tag * (d * g) * branchCost tag
  have hWick (unary : Bool) : Env (item5RelativeOccurrenceRow
      (X.sourceWickAddresses Y (j + 1) unary)
      (D.item5PositiveAddressTransport.wick X Y (j + 1) unary 0) F (weight tag) κ b s t)
      (cap unary) := by
    cases unary
    · simp only [cap, Bool.false_eq_true, ite_false, branchCost, item5SourceAllocationCount]
      with_reducible exact hBranch
    · simpa only [cap, ite_true, zero_add, pow_one, item5SourceUnaryCost] using hUnary
  refine (X.sourceFieldMarksAtPin_le_of_wickEnvelopes Y (j + 1) 0 F κ b τ
    (keep tag) cap hWick u).trans_eq ?_
  simp only [cap, ite_true, Bool.false_eq_true, ite_false, mul_add]
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
