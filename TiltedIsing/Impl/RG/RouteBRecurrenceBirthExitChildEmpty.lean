-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthEmptySlices
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceEmpty

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumBirthSiblingSide
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingSlices
import Mathlib.Tactic

/-! # Empty source allocations in a scalar child birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- An empty child at a final scalar child mark takes either the selected
local and divisor variation or the ordinary activity from its own side.
Both arrays use the normalization and degree allowance of the old parent. -/
theorem packet9_vacuumChildBirthEmpty_labelSlices
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin (m+1) → Fin (r+1))
    (c : Fin (r+1) → Item5InputComponent) (i k : Fin (r+1))
    (hnil : item5AllocationSlots owner i = []) (hc : c i ∈ Item5CenteredState.selection D (j+1) [])
    (F : Item5Cutoff) (κ τ : ℝ) {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let J := j+1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J+1)
    let Z := if i < k then Y else X
    let H (T : Item5PrimitivePrefix D) : Hist J := fun a => T.history a.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let s := infraredScale D.shell J
    let I t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
    let L := if i = k then emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b R keep (c i)
      else emptyChildLabelMass Z Z j F κ τ b R keep k i (c i)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (i = k → Item5OrdinaryRow.mass (emptyBirthPredecessorRows X J F τ keep) κ b s s < ⊤) →
    (i ≠ k → Item5OrdinaryRow.mass (Z.inheritedOrdinaryRegularRows Z J F τ keep k i) κ b s s < ⊤) →
    (i ≠ k → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Z.inheritedTaylorChild Z J F τ keep k i (v.1+1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ E B : I i → ENNReal,
      (∑' z, B z) ≤ ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
        (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.family.words i).length) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then L (d.degree i) l else 0) ∧
      ∀ (h : ChannelIx d.family) (u : Pt) (z : ∀ t, I t)
          (x : {x : Fin (r+1) → Pt // x (owner 0) = 0}),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
        Item5VacuumRootedLabel.childRequestWeight S b s *
          Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i keep ≤ E (z i) ∧
        ENNReal.ofReal ((Item5VacuumRootedLabel.parentOrientations X J d owner z c i).elim 1 (fun _ => R)) *
          E (z i) ≤ B (z i) := by
  intro J X Y Z H ζ ξ s I L hζ hξ hmax hMarked hOrd hTaylor
  by_cases hik : i = k
  · subst k
    obtain ⟨E, B, hsum, hp⟩ := Item5VacuumRootedLabel.vacuumEmptyBirthChild_labelSlices_of_regularMass
      P Q j d owner i hnil c F κ τ b R hb hR keep hζ hξ hmax (hMarked rfl)
    refine ⟨E, B, ?_, hp⟩
    simpa only [L, ite_eq_left rfl, d.length] using hsum
  · have hside : (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z (H Z)‖ := by
      by_cases hi : i < k
      · simpa only [Z, ite_eq_left hi, ξ] using hξ
      · simpa only [Z, ite_eq_right hi, ζ] using hζ
    have hζ₀ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
    have hside₀ : 1 + KernelChart.z (H Z) ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hside)
    obtain ⟨E, B, hp, hsum⟩ := Item5VacuumRootedLabel.inheritedEmptyChild_labelSlices_of_regularMass
      Z Z j rfl rfl d owner k i hnil c hc F κ τ b R hb hR keep hside₀ (hOrd hik) (hTaylor hik)
    have hnorm := item5_birthSiblingNormalizer_enorm_le hside hζ₀ hmax (d.family.words i).length
    refine ⟨E, B, ?_, ?_⟩
    · simpa only [L, ite_eq_right hik, mul_assoc] using hsum.trans (mul_le_mul' hnorm le_rfl)
    · intro h u z x v S
      rw [Item5VacuumRootedLabel.childMass_sibling_eq_diagonal X Y J d owner h c k i hik z x u F κ τ keep,
        packet9_vacuumParentOrientations_eq X Z J d owner z c i]
      exact hp h u z x

end TiltedIsing.Impl.RG.Weak51
end
