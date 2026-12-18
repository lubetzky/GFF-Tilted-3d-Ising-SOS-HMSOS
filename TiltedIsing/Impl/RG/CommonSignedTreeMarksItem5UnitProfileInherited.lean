-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileAllDepth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveInheritedStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitChronological
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport
import Mathlib.Tactic

/-! # Inherited trim of a unit-source mark -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5BranchPlacementLabel (inheritedSingletonConstant siblingRelativeTransport
  unitSourceWickBranch_env_of_predecessorBounds)

/-- The unit-source inherited successor on the same cutoff combines the
complete branch, complete unary and sharp carry bounds. Its activity
factor is shared by all three contributions. -/
theorem unitSourceRemainder_inheritedEnv_of_predecessorBounds (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ Ctrim : ENNReal, Ctrim ≠ ⊤ ∧ 1 ≤ Ctrim ∧
    ∀ (P Q : Item5PrimitivePrefix D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (j : ℕ) (birth : Option ℕ) (_hbirth : ∀ a, birth = some a → a < j + 1)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {τ b ℓ c₁ cΓ M δ δOrd q E ET D₀ D₁ : ℝ} {K d qOrd : ENNReal},
      D.sampler.Valid D.shell (j + 2) →
      0 ≤ τ → 1 ≤ b → 0 < ℓ → ℓ ≤ 1 / 192 →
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
      ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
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
      ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 2))
        (D.item5PositiveAddressTransport.marked X Y (j + 2) 0) F (weight tag) κ b t t)
        (activity tag * (d * g) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * ENNReal.ofReal (if tag then ET else E) +
            Ctrim * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost D₁ b) *
              ENNReal.ofReal (if tag then ET else E) + branchCost tag))) := by
  obtain ⟨cap, hcap, trim⟩ := markedRemainder_inherited_env_of_predecessor_and_wick D
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hCtrim₁, trim⟩ := trim κ hκ hκcap
  refine ⟨Ctrim, hCtrim, hCtrim₁, ?_⟩
  intro P Q k e v w j birth hbirth F tags τ b ℓ c₁ cΓ M δ δOrd q E ET D₀ D₁ K d qOrd
    hv hτ hb hℓ₀ hℓ hc₁ hcΓ hM hδOrd hδ₁ hE hET hsmall hK hKfin hd hqOrd
    ordinaryMark side hOrdMark hSide X₀ Y₀ X Y s t ζ keep weight activity g C branchCost
    oldPair S hp hζ hζhi hUnaryReserve hBranchReserve hz hShell hHistory hLocal hOrd hOrdSide
    hMarked hSibling tag
  obtain ⟨hH, hSource, hPair⟩ := X₀.inheritedCursors_current Y₀ (j + 1) birth hbirth
  have hX : SourceLaw X.initial := by
    cases birth
    · exact P.withUnitSource_initial_law k e v w
    · exact Q.withUnitSource_initial_law k e v w
  have hY : SourceLaw Y.initial := Q.withUnitSource_initial_law k e v w
  have hUnary := X.sourceWickUnary_env_of_shellControl Y (j + 1) 0 hκ.le (zero_lt_one.trans_le hb)
    F τ (keep tag) hH hSource hPair S hp hζ hUnaryReserve (hMarked tag)
  have hBranch := unitSourceWickBranch_env_of_predecessorBounds P Q k e v w j birth hbirth F tags
    hκ.le hτ hb hc₁ hcΓ hM hδOrd hδ₁ hE hET hsmall hK hKfin hqOrd hd
    ordinaryMark side hOrdMark hSide hζ hζhi hBranchReserve hShell hHistory hLocal
    hOrd hOrdSide hMarked hSibling tag
  have h := trim X Y hX hY j hv hH hSource F 0 b ℓ (weight tag) (zero_lt_one.trans_le hb)
    hℓ₀ hℓ hz _ _ _ (hMarked tag) hUnary hBranch
  refine h.of_le (fun _ _ => le_rfl) ?_
  simp only [zero_add, pow_one]
  change ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
      (d * activity tag * g * ENNReal.ofReal (if tag then ET else E)) +
    Ctrim * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost D₁ b) *
      (d * activity tag * g * ENNReal.ofReal (if tag then ET else E)) +
        activity tag * (d * g) * branchCost tag) ≤ _
  exact le_of_eq (by ring)

variable {D : KernelChart}

/-- The endpoint replacement has a zero positive predecessor envelope
because both prefixes use the very same unit source at the endpoint. -/
theorem withUnitSource_addressRemainderChange_zero_env (P Q : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) (m : ℕ) (F : Item5Cutoff)
    (weight : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b : ℝ) :
    let X := P.withUnitSource k e v w
    let Y := Q.withUnitSource k e v w
    let s := infraredScale D.shell 0
    Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y 0)
      (D.item5PositiveAddressTransport.marked X Y 0 m) F weight κ b s s) 0 := by
  intro X Y s
  refine ⟨fun _ => 0, ?_, by simp⟩
  rintro u ⟨r, i⟩
  apply le_of_eq
  apply relativeOccurrenceRow_eq_zero_of_cutoffMass
  rw [r.atAnchor_eq_cons u]
  exact P.withUnitSource_addressRemainderChange_zero_mass Q k e _ v w _ _ _ _ F weight

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
