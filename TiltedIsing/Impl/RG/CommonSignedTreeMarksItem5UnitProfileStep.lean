-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileInherited
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOrdinaryAddresses
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import Mathlib.Tactic

/-! # Inherited unit propagation on admissible cursors -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant siblingRelativeTransport)

/-- The inherited unit successor on the original cutoff. The tagged cap uses
the same ordinary activity normalization at input and output. The branch
acts on arbitrary ordered child allocations, with either cursor available
at every untouched child. -/
theorem unitSourceRemainder_inheritedEnv_of_admissible (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ Ctrim : ENNReal, Ctrim ≠ ⊤ ∧ 1 ≤ Ctrim ∧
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
  obtain ⟨cap, hcap, step⟩ := Item5PrimitivePrefix.unitSourceRemainder_inheritedEnv_of_predecessorBounds D
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Ctrim, hCtrim, hCtrim₁, step⟩ := step κ hκ hκcap
  refine ⟨Ctrim, hCtrim, hCtrim₁, ?_⟩
  intro P Q k e v w j J hj birth hbirth F tags κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ q η ℓ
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
  have hout := step P₀ Q₀ k e v w j birth hbirth F tags (δ := δ) (δOrd := U * δ) (q := q)
    (d := d) (qOrd := ENNReal.ofReal (U * q)) (K := K) hv hτ hb hℓ₀ hℓ
    (mul_nonneg hzpos.le hc₁) (mul_pos hzpos hcΓ) hM
    (mul_nonneg (zero_le_one.trans hU) hδ) hUδ hE hET (hRatio ▸ hLam) hK hKfin hd
    ENNReal.ofReal_lt_top ordinaryMark side hOrdMark hSide (P.oldPair (j + 1)) S hcOld.2
    hζ hζhi hreserve hbranchReserve hNewRatio hPaired (hHistory.trans hδ₁) hLocal
    hR hSib hMarked hSibling tag
  refine hout.of_le (fun _ _ => le_rfl) ?_
  dsimp only
  rw [hRatio]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
