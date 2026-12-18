-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileInherited
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileStep
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileMemory
public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceSuccessor

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitChronological
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOrdinaryAddresses
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveCarrySupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import Mathlib.Tactic

/-! # Inheritance of fixed-edge Item 5 marks on physical Taylor charts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (inheritedSingletonConstant siblingRelativeTransport
  unitSourceWickBranch_env_of_predecessorBounds)

namespace Item5PrimitivePrefix

/-- The unit-source inherited successor on the same cutoff combines the
complete branch, complete unary and sharp carry bounds. Its activity
factor is shared by all three contributions. -/
theorem physical_unitSourceRemainder_inheritedEnv_of_predecessorBounds :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ Ctrim : ENNReal, Ctrim ≠ ⊤ ∧ 1 ≤ Ctrim ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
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
  obtain ⟨cap, hcap, trim⟩ := physical_markedRemainder_inherited_env_of_predecessor_and_wick
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hCtrim₁, trim⟩ := trim κ hκ hκcap
  refine ⟨Ctrim, hCtrim, hCtrim₁, ?_⟩
  intro AD D P Q k e v w j birth hbirth F tags τ b ℓ c₁ cΓ M δ δOrd q E ET D₀ D₁ K d qOrd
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
  have h := trim AD X Y hX hY j hv hH hSource F 0 b ℓ (weight tag) (zero_lt_one.trans_le hb)
    hℓ₀ hℓ hz _ _ _ (hMarked tag) hUnary hBranch
  refine h.of_le (fun _ _ => le_rfl) ?_
  simp only [zero_add, pow_one]
  change ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
      (d * activity tag * g * ENNReal.ofReal (if tag then ET else E)) +
    Ctrim * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost D₁ b) *
      (d * activity tag * g * ENNReal.ofReal (if tag then ET else E)) +
        activity tag * (d * g) * branchCost tag) ≤ _
  exact le_of_eq (by ring)

end Item5PrimitivePrefix

namespace Item5PrescribedExpansion

/-- The inherited unit successor on the original cutoff. The tagged cap uses
the same ordinary activity normalization at input and output. The branch
acts on arbitrary ordered child allocations, with either cursor available
at every untouched child. -/
theorem physical_unitSourceRemainder_inheritedEnv_of_admissible :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ Ctrim : ENNReal, Ctrim ≠ ⊤ ∧ 1 ≤ Ctrim ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (j J : ℕ) (hj : j + 1 ≤ J) (birth : Option ℕ)
      (hbirth : ∀ a, birth = some a → a < j + 1)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ B₀ E ET : ℝ}
      {K d : ENNReal},
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      D.sampler.Valid D.shell (j + 2) →
      0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ δ → 0 ≤ q → 0 ≤ B₀ →
      0 ≤ E → 0 ≤ ET → 0 < ℓ → ℓ ≤ 1 / 192 →
      Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      1 ≤ K → K < ⊤ → d < ⊤ →
      ∀ (ordinaryMark side : Bool → ENNReal),
      (∀ tag, ordinaryMark tag ≤ K) →
      (∀ tag, side tag +
        (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b 1)) ≤ K) →
      let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
      let lam := c₁ / cΓ
      U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
      let P₀ := P.toPrimitive
      let Q₀ := Q.toPrimitive
      let old := birth.elim P₀ (P₀.replaceBefore Q₀)
      let new := P₀.replaceBefore Q₀ (birth.elim 0 Nat.succ)
      let X₀ := P₀.withUnitSource k e v w
      let Y₀ := Q₀.withUnitSource k e v w
      let X := birth.elim X₀ (X₀.replaceBefore Y₀)
      let Y := X₀.replaceBefore Y₀ (birth.elim 0 Nat.succ)
      let s := infraredScale D.shell (j + 1)
      let t := infraredScale D.shell (j + 2)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ a ∈ ts, a ∈ tags
      let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let activity (tag : Bool) := if tag then ENNReal.ofReal (U * q) else 1
      let g := ENNReal.ofReal (item5UnitProfile k (j + 1))
      let N (A : Item5RemainderSlot → Item5AddressFamily) (tag : Bool) :=
        Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (weight tag)) κ b s s
      (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ tag,
        N (Z.addressRemainder (j + 1)) tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ tag, N (old.addressRemainderChange new (j + 1)) tag ≤ d * activity tag * ordinaryMark tag) →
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
            Ctrim * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) *
              ENNReal.ofReal (if tag then ET else E) +
              ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
                else ENNReal.ofReal (2 * lam * (U * δ) * E)) +
                K ^ 3 * item5SourceAllocationCount lam 0)))) := by
  obtain ⟨cap, hcap, step⟩ := Item5PrimitivePrefix.physical_unitSourceRemainder_inheritedEnv_of_predecessorBounds
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hCtrim₁, step⟩ := step κ hκ hκcap
  refine ⟨Ctrim, hCtrim, hCtrim₁, ?_⟩
  intro AD D P Q k e v w j J hj birth hbirth F tags κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ
    B₀ E ET K d hP hTags hv hτ hrate hb hc₁ hcΓ hM hδ hq hB₀ hE hET hℓ₀ hℓ
    hsmall hzδ hratio hdegree hK hKfin hd ordinaryMark side hOrdMark hSide U lam hUδ hLam
    P₀ Q₀ old new X₀ Y₀ X Y s t keep weight activity g N hOrd hMark hMarked hSibling tag
  have hX : X = old.withUnitSource k e v w := by
    cases birth with
    | none => rfl
    | some a => exact (P₀.withUnitSource_replaceBefore Q₀ k e v w a).symm
  have hY : Y = new.withUnitSource k e v w :=
    (P₀.withUnitSource_replaceBefore Q₀ k e v w _).symm
  let ζ := 1 + (X.history (j + 1)).2
  have hcOld : X.history (j + 1) = P.history (j + 1) ∧
      X.paired (j + 1) = rescalePairing (P.oldPair (j + 1)) ζ := by
    rw [hX]
    cases birth with
    | none => exact ⟨rfl, rfl⟩
    | some a =>
      have ha := Nat.not_lt.mpr (hbirth a rfl).le
      simp only [ζ, X, X₀, Y₀, old, Option.elim, Item5PrimitivePrefix.replaceBefore, ha, ite_false,
        P₀, Item5PrescribedExpansion.toPrimitive, Item5PrimitivePrefix.withUnitSource, eq_self, and_self]
  obtain ⟨hLoc, hz, _, _, hShell⟩ := hP.2.2.2.2.2.2 (j + 1) hj
  have hz' : ‖(X.history (j + 1)).2‖ ≤ 1 / 96 := by rw [hcOld.1]; exact hz.trans hsmall
  have hζlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have hh := norm_sub_le ζ (X.history (j + 1)).2
    rw [show ζ - (X.history (j + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at hh
    linarith
  have hζhi : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (X.history (j + 1)).2
    rw [norm_one] at hh
    change ‖ζ‖ ≤ _ at hh
    linarith
  have hzpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hzpos
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hdiv : cΓ' / ‖ζ‖ = cΓ := by unfold cΓ'; field_simp
  have hRatio : c₁' / cΓ' = lam := by unfold c₁' cΓ' lam; exact mul_div_mul_left _ _ hzpos.ne'
  have hreserve := jetKernelOneStep_history_self_reserve _ _ hζlo hdegree
  have hbranchReserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1 := by
    rw [hdiv]
    linarith [show 0 ≤ Real.sqrt cΓ / b by positivity]
  have hPaired : D.item5ShellControl (j + 1) (X.paired (j + 1))
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hcOld.2]
    exact D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j (by positivity) hrate hShell) ζ hζ
  have hWide : κ ≤ κWide := by
    have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := Real.le_sqrt_of_sq_le (by simp)
    exact (le_add_of_nonneg_right hτ).trans
      ((le_mul_of_one_le_right (add_nonneg hκ.le hτ) hroot).trans hrate)
  have hBase : Nonempty (JetKernelTreeShellControl (P.oldPair (j + 1)) κ s c₁ cΓ) := by
    cases hl : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl (P.oldPair (j + 1)) κWide s c₁ cΓ) := by
        simpa only [KernelChart.item5ShellControl, hl] using hShell
      exact ⟨S.lowerRate hκ.le hWide⟩
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl (P.oldPair (j + 1)) κWide s c₁ cΓ M) := by
        simpa only [KernelChart.item5ShellControl, hl] using hShell
      have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := Real.le_sqrt_of_sq_le (by simp)
      exact ⟨S.shell.lowerRate hκ.le (hWide.trans (le_mul_of_one_le_right (hκ.le.trans hWide) hroot))⟩
  obtain ⟨S⟩ := hBase
  have hHistory : max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ δ := by
    rw [hcOld.1]
    exact max_le hLoc (hz.trans hzδ)
  have hU : 1 ≤ U := le_max_left _ _
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU).trans hUδ
  have hLocal a (ha : keep a [some (j + 1)]) :
      max ‖(X.history (j + 1)).1‖ ‖(X.history (j + 1)).2‖ ≤ if a then q else δ := by
    cases a
    · exact hHistory
    · have htag : some (j + 1) ∈ tags := by simpa using ha rfl
      rw [hcOld.1, ite_eq_left rfl]
      have h := hTags.2 (j + 1) hj htag
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  have hNewHistory : Y.history (j + 1) = X.history (j + 1) :=
    (X₀.inheritedCursors_current Y₀ (j + 1) birth hbirth).1.symm
  have hNewRatio : ‖(Y.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) := by
    rw [hNewHistory, hcOld.1]
    exact hz.trans hratio
  have hRegular (r : ℕ) (i p : Fin (r + 2)) a :
      X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep a) i p =
        old.inheritedOrdinaryRegularRows new (j + 1) F τ (keep a) i p := by
    funext u
    unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
    by_cases h : p = i
    · rw [ite_eq_left h, ite_eq_left h, hX, hY,
        old.withUnitSource_addressRemainderChange_nil new _ _ _ _ _ u.slot rfl]
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases hp : p < i
      · rw [ite_eq_left hp, ite_eq_left hp, hY, new.withUnitSource_addressRemainder_nil _ _ _ _ _ u.slot rfl]
      · rw [ite_eq_right hp, ite_eq_right hp, hX, old.withUnitSource_addressRemainder_nil _ _ _ _ _ u.slot rfl]
  have hR r (i : Fin (r + 2)) a :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep a) i i) κ b s s ≤
        d * activity a * ordinaryMark a := by
    rw [hRegular]
    unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
    simp only [ite_true]
    exact hMark a
  have hSib r (i p : Fin (r + 2)) (hi : p ≠ i) a :
      Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep a) i p) κ b s s +
        ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * (if a then q else δ)) ≤
          if a then ENNReal.ofReal (U * q) else ENNReal.ofReal (U * δ) := by
    let Z := if p < i then new else old
    have hZ : Z = old ∨ Z = new := by unfold Z; split <;> simp
    have hr : Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep a) i p) κ b s s ≤
        ENNReal.ofReal (B₀ * (if a then q else δ)) := by
      rw [hRegular]
      unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
      simpa only [ite_eq_right hi] using hOrd Z hZ a
    have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
    have ha : 0 ≤ (if a then q else δ) := by cases a <;> assumption
    refine (add_le_add hr le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hB₀ ha) (mul_nonneg hC ha), ← add_mul]
    cases a
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hδ)
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hq)
  have hout := step AD P₀ Q₀ k e v w j birth hbirth F tags (δ := δ) (δOrd := U * δ) (q := q)
    (d := d) (qOrd := ENNReal.ofReal (U * q)) (K := K) hv hτ hb hℓ₀ hℓ
    (mul_nonneg hzpos.le hc₁) (mul_pos hzpos hcΓ) hM
    (mul_nonneg (zero_le_one.trans hU) hδ) hUδ hE hET (hRatio ▸ hLam) hK hKfin hd
    ENNReal.ofReal_lt_top ordinaryMark side hOrdMark hSide (P.oldPair (j + 1)) S hcOld.2
    hζ hζhi hreserve hbranchReserve hNewRatio hPaired (hHistory.trans hδ₁) hLocal
    hR hSib hMarked hSibling tag
  refine hout.of_le (fun _ _ => le_rfl) ?_
  dsimp only
  rw [hRatio]

end Item5PrescribedExpansion

private theorem unitProfile_memory_succ_le (k n a : ℕ) (ha : a ≤ n) :
    (2 : ℝ) ^ (-(3 / 4 : ℝ)) * (item5UnitProfile k n * memory (1 / 2) n a) ≤
      item5UnitProfile k (n + 1) * memory (1 / 2) (n + 1) a := by
  have hsub : n + 1 - a = (n - a) + 1 := by omega
  have hm : memory (1 / 2) (n + 1) a = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * memory (1 / 2) n a := by
    unfold memory
    rw [hsub, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.rpow_add (by norm_num), mul_comm]
  rw [item5UnitProfile_succ, hm]
  have he : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
      (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [add_mul]
  calc
    _ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k n *
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * memory (1 / 2) n a) := by
      rw [← he]
      ring
    _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by split <;> norm_num) (by unfold memory; positivity))

private theorem unitMemory_from_birth {Good : ℕ → Prop} {b J : ℕ} (seed : Good b)
    (step : ∀ j, b ≤ j → j + 1 ≤ J → Good j → Good (j + 1)) :
    ∀ j, b ≤ j → j ≤ J → Good j := by
  intro j
  induction j with
  | zero =>
    intro hj _
    exact Nat.eq_zero_of_le_zero hj ▸ seed
  | succ j ih =>
    intro hj hJ
    by_cases he : b = j + 1
    · exact he ▸ seed
    · have hj' : b ≤ j := by omega
      exact step j hj' hJ (ih hj' (by omega))

namespace Item5PrescribedExpansion

/-- Propagate a unit-source mark from its first outgoing shell. The ordinary
inputs are the original chronological mass bounds and the one-sided unit
inputs are taken at both cursors. The remaining seed is a bound at the
actual variation birth. -/
theorem physical_unitSourceRemainder_memory_of_birth_and_cutoffs :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ Ctrim : ENNReal, Ctrim ≠ ⊤ ∧ 1 ≤ Ctrim ∧
    ∀ AD : AdaptedInfraredCutoffData, let D := physicalKernelChart AD false
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (J : ℕ) (birth : Option ℕ) (hBirth : birth.getD 0 ≤ J)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ B₀ E ET aIn C Ctag B BT : ℝ}
      {a : ℕ → ℝ} {K : ENNReal},
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      (∀ j, D.sampler.Valid D.shell (j + 1)) →
      0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ δ → 0 ≤ q → 0 ≤ B₀ →
      0 ≤ E → 0 ≤ ET → 0 ≤ C → 0 ≤ Ctag → 0 ≤ B → 0 ≤ BT → 0 < ℓ → ℓ ≤ 1 / 192 →
      Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      1 ≤ K → K < ⊤ →
      let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
      let lam := c₁ / cΓ
      U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
      let side (tag : Bool) := ENNReal.ofReal (if tag then BT else B)
      let ordinaryMark (tag : Bool) := ENNReal.ofReal (2 * (if tag then Ctag else C))
      (∀ tag, ordinaryMark tag ≤ K) →
      (∀ tag, side tag +
        (if tag then 0 else ENNReal.ofReal (inheritedSingletonConstant b 1)) ≤ K) →
      let cap (tag : Bool) := ENNReal.ofReal (if tag then ET else E)
      let decay := (2 : ℝ) ^ (-(3 / 4 : ℝ))
      (∀ tag, ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * cap tag +
        Ctrim * (ENNReal.ofReal ((2 : ℝ)⁻¹ * item5SourceUnaryCost cΓ b) * cap tag +
          ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
            else ENNReal.ofReal (2 * lam * (U * δ) * E)) +
            K ^ 3 * item5SourceAllocationCount lam 0)) ≤ ENNReal.ofReal decay * cap tag) →
      let old := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
      let X := old.withUnitSource k e v w
      let Y := new.withUnitSource k e v w
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      let weight tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let activity (tag : Bool) := if tag then ENNReal.ofReal (U * q) else 1
      let N (A : Item5RemainderSlot → Item5AddressFamily) (n : ℕ) (tag : Bool) :=
        let s := infraredScale D.shell n
        Item5OrdinaryRow.mass (fun r => (A r.slot).cutoffMass F (weight tag)) κ b s s
      let T := D.item5PositiveAddressTransport
      let Row (n : ℕ) (tag : Bool) :=
        let s := infraredScale D.shell n
        item5RelativeOccurrenceRow (X.addressRemainderChange Y n) (T.marked X Y n 0) F (weight tag) κ b s s
      let d (n : ℕ) := birth.elim aIn a * memory (1 / 2) n (birth.getD 0)
      let g (n : ℕ) := item5UnitProfile k n
      let bound n tag := activity tag * (ENNReal.ofReal (d n) * ENNReal.ofReal (g n)) * cap tag
      (∀ Z : Item5PrimitivePrefix D, Z = old ∨ Z = new → ∀ n ≤ J, ∀ tag,
        N (Z.addressRemainder n) n tag ≤ ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ j, birth.getD 0 ≤ j → j ≤ J → ∀ tag,
        N (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
          ENNReal.ofReal ((if tag then Ctag * q else C) *
            birth.elim aIn a * memory (3 / 4) j (birth.getD 0))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ n ≤ J, ∀ tag,
        let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (Z.addressRemainder n)
          (T.remainder Z n 0) F (weight tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * g n) * side tag)) →
      (∀ tag, Env (Row (birth.getD 0 + 1) tag) (bound (birth.getD 0 + 1) tag)) →
      ∀ j, birth.getD 0 ≤ j → j ≤ J → ∀ tag, Env (Row (j + 1) tag) (bound (j + 1) tag) := by
  obtain ⟨cap, hcap, step⟩ := physical_unitSourceRemainder_inheritedEnv_of_admissible
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hCtrim₁, step⟩ := step κ hκ hκcap
  refine ⟨Ctrim, hCtrim, hCtrim₁, ?_⟩
  intro AD D P Q k e v w J birth hBirth F tags κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ
    B₀ E ET aIn C Ctag B BT a K hP hPT hDiff hValid hτ hrate hb hc₁ hcΓ hM hδ hq hB₀ hE hET
    hC hCT hB hBT hℓ₀ hℓ hz hzδ hratio hdegree hK hKfin U lam hUδ hLam
    side ordinaryMark hOrdMark hSide cap decay hContract old new X Y keep weight activity N T Row d g
    bound hOrd hMark hOneSide seed
  let X₀ := P.toPrimitive.withUnitSource k e v w
  let Y₀ := Q.toPrimitive.withUnitSource k e v w
  let X' := birth.elim X₀ (X₀.replaceBefore Y₀)
  let Y' := X₀.replaceBefore Y₀ (birth.elim 0 Nat.succ)
  have hX : X' = X := by
    cases birth with
    | none => rfl
    | some t => exact (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w t).symm
  have hY : Y' = Y :=
    (P.toPrimitive.withUnitSource_replaceBefore Q.toPrimitive k e v w _).symm
  have hAct : 0 ≤ birth.elim aIn a := by
    cases birth with
    | none => exact hDiff.1
    | some t => exact (hDiff.2.2.2 t hBirth).1
  have hg n : 0 ≤ g n := by unfold g item5UnitProfile memory; split <;> positivity
  have hd n : 0 ≤ d n := by unfold d memory; positivity
  have hU : 1 ≤ U := le_max_left _ _
  have hq' : q ≤ U * q := le_mul_of_one_le_left hq hU
  have hActivity (tag : Bool) : ENNReal.ofReal (if tag then q else 1 : ℝ) ≤ activity tag := by
    cases tag
    · simp [activity]
    · exact ENNReal.ofReal_le_ofReal hq'
  have advance j (hj : birth.getD 0 ≤ j) (hJ : j + 1 ≤ J)
      (ih : ∀ tag, Env (Row (j + 1) tag) (bound (j + 1) tag)) (tag : Bool) :
      Env (Row (j + 2) tag) (bound (j + 2) tag) := by
    have hbirth t (he : birth = some t) : t < j + 1 := by
      simpa only [he, Option.getD] using Nat.lt_succ_of_le hj
    have hMark' tag :
        N (old.addressRemainderChange new (j + 1)) (j + 1) tag ≤
          ENNReal.ofReal (d (j + 1)) * activity tag * ordinaryMark tag := by
      refine (hMark j hj (by omega) tag).trans ?_
      let m := birth.elim aIn a * memory (3 / 4) j (birth.getD 0)
      have hm : m ≤ 2 * d (j + 1) := by
        calc
          _ ≤ birth.elim aIn a * (2 * memory (1 / 2) (j + 1) (birth.getD 0)) :=
            mul_le_mul_of_nonneg_left (item5_memory_pred_threeQuarters_le_half j _) hAct
          _ = _ := by unfold d; ring
      have he : (if tag then Ctag * q else C) * birth.elim aIn a * memory (3 / 4) j (birth.getD 0) =
          ((if tag then q else 1) * (if tag then Ctag else C)) * m := by
        cases tag <;> simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, m] <;> ring
      have htag : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
      have hconst : 0 ≤ (if tag then Ctag else C : ℝ) := by cases tag <;> assumption
      rw [he]
      refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (mul_nonneg htag hconst))).trans ?_
      rw [show (if tag then q else 1) * (if tag then Ctag else C) * (2 * d (j + 1)) =
          d (j + 1) * (if tag then q else 1) * (2 * (if tag then Ctag else C)) by ring,
        ENNReal.ofReal_mul (mul_nonneg (hd _) htag), ENNReal.ofReal_mul (hd _)]
      exact mul_le_mul_left (mul_le_mul_right (hActivity tag) _) _
    let s := infraredScale D.shell (j + 1)
    have hSibling tag (z : Bool) :
        Env (item5RelativeOccurrenceRow
          (Item5ChildRequest.siblingSide (X'.addressRemainder (j + 1)) (Y'.addressRemainder (j + 1)) z)
          (siblingRelativeTransport X' Y' (j + 1) z 0) F (weight tag) κ b s s)
          (activity tag * ENNReal.ofReal (g (j + 1)) * side tag) := by
      rw [hX, hY]
      have hm : ENNReal.ofReal ((if tag then q else 1) * g (j + 1)) * side tag ≤
          activity tag * ENNReal.ofReal (g (j + 1)) * side tag := by
        rw [ENNReal.ofReal_mul (by cases tag <;> simp [hq] : 0 ≤ (if tag then q else 1 : ℝ))]
        exact mul_le_mul_left (mul_le_mul_left (hActivity tag) _) _
      cases z
      · exact (hOneSide X (Or.inl rfl) (j + 1) hJ tag).of_le (fun _ _ => le_rfl) hm
      · exact (hOneSide Y (Or.inr rfl) (j + 1) hJ tag).of_le (fun _ _ => le_rfl) hm
    have hPrev tag :
        Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' (j + 1))
          (T.marked X' Y' (j + 1) 0) F (weight tag) κ b s s)
          (ENNReal.ofReal (d (j + 1)) * activity tag * ENNReal.ofReal (g (j + 1)) * cap tag) := by
      rw [hX, hY]
      exact (ih tag).of_le (fun _ _ => le_rfl) (le_of_eq (by unfold bound; ring))
    have hout := step AD P Q k e v w j J hJ birth hbirth F tags hP hPT (hValid (j + 1)) hτ hrate
      hb hc₁ hcΓ hM hδ hq hB₀ hE hET hℓ₀ hℓ hz hzδ hratio hdegree hK hKfin
      (d := ENNReal.ofReal (d (j + 1))) ENNReal.ofReal_lt_top
      ordinaryMark side hOrdMark hSide hUδ hLam
      (fun Z hZ tag => hOrd Z hZ (j + 1) hJ tag) hMark' hPrev hSibling tag
    change Env (item5RelativeOccurrenceRow (X'.addressRemainderChange Y' (j + 2))
      (T.marked X' Y' (j + 2) 0) F (weight tag) κ b (infraredScale D.shell (j + 2))
      (infraredScale D.shell (j + 2))) _ at hout
    rw [hX, hY] at hout
    refine hout.of_le (fun _ _ => le_rfl) ?_
    refine (mul_le_mul_right (hContract tag) _).trans ?_
    have hmul : ENNReal.ofReal decay * (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1))) ≤
        ENNReal.ofReal (d (j + 2)) * ENNReal.ofReal (g (j + 2)) := by
      have hp := unitProfile_memory_succ_le k (j + 1) (birth.getD 0) (hj.trans (Nat.le_succ _))
      rw [← ENNReal.ofReal_mul (hd _), ← ENNReal.ofReal_mul (hd _),
        ← ENNReal.ofReal_mul (show 0 ≤ decay by unfold decay; positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = birth.elim aIn a * (decay * (g (j + 1) * memory (1 / 2) (j + 1) (birth.getD 0))) := by
          unfold d; ring
        _ ≤ birth.elim aIn a * (g (j + 2) * memory (1 / 2) (j + 2) (birth.getD 0)) :=
          mul_le_mul_of_nonneg_left hp hAct
        _ = _ := by unfold d; ring
    unfold bound
    rw [show activity tag * (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1))) *
        (ENNReal.ofReal decay * cap tag) =
        activity tag * (ENNReal.ofReal decay *
          (ENNReal.ofReal (d (j + 1)) * ENNReal.ofReal (g (j + 1)))) * cap tag by ring]
    exact mul_le_mul_left (mul_le_mul_right hmul _) _
  let Good (j : ℕ) := ∀ tag, Env (Row (j + 1) tag) (bound (j + 1) tag)
  have hAdvance j (hj : birth.getD 0 ≤ j) (hJ : j + 1 ≤ J) (ih : Good j) : Good (j + 1) :=
    advance j hj hJ ih
  exact unitMemory_from_birth (Good := Good) seed hAdvance

end Item5PrescribedExpansion

end TiltedIsing.Impl.RG.Packet3
