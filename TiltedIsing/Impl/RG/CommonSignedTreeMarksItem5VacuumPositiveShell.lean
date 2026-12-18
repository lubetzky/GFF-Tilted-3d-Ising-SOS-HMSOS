-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthAdmissible
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChronological

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import Mathlib.Tactic

/-! # The weighted scalar comparison on a positive shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel Item5VacuumRootedLabel

/-- The entire chronological scalar comparison on a positive shell, from the
marked and unmarked remainder estimates at its input. This sums over all
earlier births and the current primitive switch on one original cutoff. -/
theorem weightedScalar_positive_le_of_predecessors
    {D : KernelChart} (m : ℕ) {b c₁ cΓ M Cs B₀ B : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j + 1 ≤ J →
    ∀ (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool)
      {κ κWide τ bWide ρ Cend Cz δ q η aIn : ℝ} {a : ℕ → ℝ},
    0 ≤ κ → 0 ≤ τ → (12 * κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
    0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
    P.OrdinaryEndpointBudget κWide bWide J tags q →
    Q.OrdinaryEndpointBudget κWide bWide J tags q →
    let k := j + 1
    let s := infraredScale D.shell k
    let t := infraredScale D.shell (k + 1)
    let G := (2 : ℝ) ^ (η * (k : ℝ))
    let U₀ := B₀ + D.item5OrdinaryBranchLocalConstant b M
    let U := max 1 (max U₀ ((Item5InputComponent.all.card : ℝ) * U₀))
    let old (birth : Option ℕ) := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
    let new (birth : Option ℕ) := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
    let activity (flag : Bool) : ℝ := if flag then q else 1
    let changeCost (birth : Option ℕ) := birth.elim aIn a * memory (1 / 4) k (birth.getD 0)
    let select (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (select flag)
    U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
    (∀ birth, birth.getD 0 ≤ k → ∀ Z : Item5PrimitivePrefix D, Z = old birth ∨ Z = new birth →
      ∀ flag, Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z k F τ (select flag)) (12 * κ) b s s ≤
        ENNReal.ofReal (B₀ * (if flag then q else δ))) →
    (∀ birth, birth.getD 0 ≤ k → ∀ Z : Item5PrimitivePrefix D, Z = old birth ∨ Z = new birth →
      ∀ flag o, o ≤ m → Env (item5RelativeOccurrenceRow (Z.addressRemainder k)
        (D.item5PositiveAddressTransport.remainder Z k o) F (w flag) (12 * κ) b s s)
        (ENNReal.ofReal (activity flag * G ^ (o + 1) * B))) →
    (∀ birth, birth.getD 0 < k → ∀ flag, Item5OrdinaryRow.mass
        (fun p => ((old birth).addressRemainderChange (new birth) k p.slot).cutoffMass F (w flag))
        (12 * κ) b s s ≤ ENNReal.ofReal (changeCost birth * activity flag * B₀)) →
    (∀ birth, birth.getD 0 < k → ∀ o ≤ m, ∀ flag, Env
      (item5RelativeOccurrenceRow ((old birth).addressRemainderChange (new birth) k)
        (D.item5PositiveAddressTransport.marked (old birth) (new birth) k o) F (w flag) (12 * κ) b s s)
      (ENNReal.ofReal (changeCost birth * activity flag * G ^ (o + 1) * B))) →
    ∀ (keep : ∀ o : Item5Observation,
      (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).Ix → Prop)
      (path : ∀ o : Item5Observation,
        (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).ConnectingSegments),
      (∀ o i, keep o i → select tag
        ((Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).ordinaryEndpoints i)) →
      jointSectorMass (Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).markedMass
          D F τ (keep o) (path o) : ℂ)) 0) κ b t 0 m ≤
        ENNReal.ofReal (activity tag * C * G ^ (m + 1) * activities k (1 / 4) aIn a) := by
  obtain ⟨Cf, hCf, fresh⟩ := pinnedVacuumBirth_le_of_admissible_and_predecessors
    (D := D) m hb hc₁ hcΓ hM hCs hB₀ hB hdegree
  obtain ⟨Ci, hCi, inherited⟩ := pinnedVacuumInherited_le_of_admissible_and_predecessors
    (D := D) m hb hc₁ hcΓ hM hCs hB₀ hB hdegree
  let C := max Cf Ci
  have hC : 0 ≤ C := hCf.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro P Q j J hj F tags tag κ κWide τ bWide ρ Cend Cz δ q η aIn a
    hκ hτ hrate hδ hq hsmall hzδ hP hQ hPQ hTagsP hTagsQ k s t G U₀ U old new activity changeCost
    select w hUδ hUbranch hOrd hSide hMarkOrd hMark keep path hkeep
  have hκ' : 0 ≤ 12 * κ := by positivity
  have hGrowth : G ^ (m + 1) = (2 : ℝ) ^ ((m + 1 : ℕ) * η * k) := by
    dsimp only [G]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have ha (l : ℕ) (hl : l ≤ k) : 0 ≤ a l := (hPQ.2.2.2 l (hl.trans hj)).1
  have hActivity : 0 ≤ activity tag := by cases tag <;> simp [activity, hq]
  have hd (birth : Option ℕ) (hbirth : birth.getD 0 ≤ k) : 0 ≤ changeCost birth := by
    have hcost : 0 ≤ birth.elim aIn a := by
      cases birth with
      | none => exact hPQ.1
      | some l => exact ha l hbirth
    exact mul_nonneg hcost (Real.rpow_nonneg (by norm_num) _)
  have hsmallAt (V : ℝ) (hV : V ≤ U) : V * δ ≤ 1 ∧ (c₁ / cΓ) * (V * δ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hV hδ
    exact ⟨hh.trans hUδ, (mul_le_mul_of_nonneg_left hh (by positivity)).trans hUbranch⟩
  have hUf := hsmallAt _ (max_le_max le_rfl (le_max_right U₀ _))
  have hUi := hsmallAt _ (max_le_max le_rfl (le_max_left U₀ _))
  have hInh (birth : Option ℕ) (hbirth : birth.getD 0 < k) (u : Pt) :=
    inherited P Q j J hj birth (fun l hl => by simpa only [hl, Option.getD_some] using hbirth)
      F tags tag u hκ' hτ hrate hδ hq (hd birth hbirth.le) hsmall hzδ hP hTagsP
      hUi.1 hUi.2 (hOrd birth hbirth.le) (hMarkOrd birth hbirth)
      (fun o ho flag z => by
        cases z
        · exact hSide birth hbirth.le (old birth) (.inl rfl) flag o ho
        · exact hSide birth hbirth.le (new birth) (.inr rfl) flag o ho)
      (hMark birth hbirth)
  have hFresh (u : Pt) := fresh P Q j J hj F tags tag u hκ' hτ hrate hδ hq hsmall hzδ
    hP hQ hPQ hTagsP hTagsQ hUf.1 hUf.2 (hOrd (some k) le_rfl) (hSide (some k) le_rfl)
  rw [hGrowth] at *
  refine Item5Observation.weightedScalar_le_of_pinnedSwitchMemory P.toPrimitive Q.toPrimitive k m
    F a hκ hτ hC hq hPQ.1 ha tag tags keep path hkeep ?_
  intro i u
  rcases i with _ | l
  · have h := hInh none (Nat.succ_pos j) u
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg
      (mul_nonneg hActivity (by positivity)) (hd none (Nat.zero_le k)))
  · obtain he | hl := eq_or_lt_of_le (Nat.le_of_lt_succ l.isLt)
    · have h := hFresh u
      simp only [Option.elim, he, show memory (1 / 4) k k = 1 by simp [memory], mul_one]
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg
        (mul_nonneg hActivity (by positivity)) (ha k le_rfl))
    · have h := hInh (some l.val) hl u
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg
        (mul_nonneg hActivity (by positivity)) (hd (some l.val) hl.le))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
