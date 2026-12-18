-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedBranchEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # Inherited branching with a fixed-edge source birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The one-source growth factor for an insertion born at shell `k`.
It vanishes before birth and decreases with the distance from the birth. -/
@[expose] noncomputable def item5UnitProfile (k j : ℕ) : ℝ :=
  if k ≤ j then memory (1 / 4) j k else 0

/-- The fixed source table is dominated by its birth profile, including
before the insertion is present. -/
theorem Item5PrimitivePrefix.withUnitSource_source_norm_le_profile {D : KernelChart}
    (P : Item5PrimitivePrefix D) (k j : ℕ) (e f : CoefficientRgEdge) (v w a b : Fin 2) :
    ‖(P.withUnitSource k e v w).source j f a b‖ ≤ item5UnitProfile k j := by
  by_cases hj : j = k
  · subst j
    simp only [withUnitSource, ite_true, item5UnitProfile, le_refl, memory, Nat.sub_self,
      Nat.cast_zero, mul_zero, Real.rpow_zero]
    split <;> simp
  · have hprofile : 0 ≤ item5UnitProfile k j := by
      unfold item5UnitProfile memory
      split <;> positivity
    simpa only [withUnitSource, hj, ite_false, norm_zero] using hprofile

namespace Item5BranchPlacementLabel

/-- On the original cutoff, an inherited branch with a factored source
carries the birth profile exactly once. The estimate uses arbitrary
ordered allocations at every arity and allows the marked child and the
child providing the required ordinary tag to differ. -/
theorem unitSourceWickBranch_env_of_predecessorBounds {D : KernelChart}
    (P₀ Q₀ : Item5PrimitivePrefix D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    (j : ℕ) (birth : Option ℕ) (hbirth : ∀ a, birth = some a → a < j + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ b c₁ cΓ M δ δOrd q E ET : ℝ} {K qOrd d : ENNReal}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδOrd : 0 ≤ δOrd) (hδ₁ : δOrd ≤ 1) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hsmall : (c₁ / cΓ) * δOrd ≤ 1)
    (hK : 1 ≤ K) (hfinK : K < ⊤) (hqOrd : qOrd < ⊤) (hd : d < ⊤)
    (ordinaryMark side : Bool → ENNReal)
    (hOrdMark : ∀ tag, ordinaryMark tag ≤ K)
    (hSide : ∀ tag, side tag +
      (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b 1)) ≤ K) :
    let P := P₀.withUnitSource k e v w
    let Q := Q₀.withUnitSource k e v w
    let X := birth.elim P (fun a => P.replaceBefore Q a)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let ζ := 1 + (X.history (j + 1)).2
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ a ∈ ts, a ∈ tags
    let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let activity (tag : Bool) := if tag then qOrd else 1
    let g := ENNReal.ofReal (item5UnitProfile k (j + 1))
    let C := D.item5OrdinaryBranchLocalConstant b M
    let S := ENNReal.ofReal ((max 1 (c₁ / cΓ)) ^ 2) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ 3 * (1 / 2 : ℝ) ^ r)
    ζ ≠ 0 → ‖ζ‖ ≤ 2 →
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
    (∀ tag (z : Bool), Env (item5RelativeOccurrenceRow
        (Item5ChildRequest.siblingSide (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1)) z)
        (siblingRelativeTransport X Y (j + 1) z 0) F (weight tag) κ b s s)
      (activity tag * g * side tag)) →
    ∀ tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y (j + 1) false)
      (D.item5PositiveAddressTransport.wick X Y (j + 1) false 0) F (weight tag) κ b s t)
      (activity tag * (d * g) *
        ((if tag then ENNReal.ofReal (2 * (c₁ / cΓ) * (δOrd * ET + E))
          else ENNReal.ofReal (2 * (c₁ / cΓ) * δOrd * E)) + K ^ 3 * S)) := by
  intro P Q X Y s t ζ keep weight activity g C S hζ hζnorm hreserve hShell hhistory hlocal
    hreg hregSide hmarked hsibling tag
  let pivot (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (c.family.words i).length := ⟨0, by rw [c.length i]; omega⟩
  have hSource (f : CoefficientRgEdge) (a b : Fin 2) :
      ‖X.source (j + 1) f a b‖ ≤ 1 * item5UnitProfile k (j + 1) := by
    have hcur : X.source (j + 1) = P.source (j + 1) := by
      cases birth with
      | none => rfl
      | some l =>
        have hl := Nat.not_lt.mpr (hbirth l rfl).le
        simp only [X, Option.elim, Item5PrimitivePrefix.replaceBefore, hl, ite_false]
    rw [hcur, one_mul]
    exact P₀.withUnitSource_source_norm_le_profile k (j + 1) e f v w a b
  have h := sourceWickBranch_env_of_predecessorBounds (m := 0) (Cs := 1) P Q j birth hbirth
    [e] (by rfl) pivot F tags hκ hτ hb hc₁ hcΓ hM zero_le_one
    hδOrd hδ₁ hE hET hsmall hK hfinK hqOrd hd ordinaryMark (fun a _ => side a)
    (fun a _ => ENNReal.ofReal (if a then ET else E)) hOrdMark (fun a _ _ => hSide a)
    (fun _ _ hu => (Nat.not_lt_zero _ hu).elim) ⟨rfl, rfl⟩ hζ hζnorm hreserve hShell
    hSource hhistory hlocal hreg hregSide
    (fun u hu a => by
      have hu₀ := Nat.eq_zero_of_le_zero hu
      subst u
      simpa only [zero_add, pow_one] using hmarked a)
    (fun u hu a z => by
      have hu₀ := Nat.eq_zero_of_le_zero hu
      subst u
      simpa only [zero_add, pow_one] using hsibling a z) tag
  simpa only [List.length_cons, List.length_nil, zero_add, pow_one] using h

end Item5BranchPlacementLabel

end TiltedIsing.Impl.RG.Packet3
