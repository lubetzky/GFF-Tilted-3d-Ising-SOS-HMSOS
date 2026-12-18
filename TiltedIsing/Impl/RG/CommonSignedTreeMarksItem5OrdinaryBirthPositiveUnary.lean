-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnaryComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnarySelectedSum

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedSummed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

/-! # Ordinary unary primitive births on positive shells -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel

/-- All selected-child and covariance placements in a positive-shell
ordinary unary birth cost the same primitive activity. The selected
ratio term inherits the predecessor's tag, and the selected local term
has the empty tag list. -/
theorem ordinaryWickMarkMass_unary_birth_le_of_admissible
    {D : KernelChart} {b c₁ cΓ B M : ℝ}
    (hb : 1 ≤ b) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → κ ≤ κWide → 0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, old.ordinaryWickMarkMass new F t true κ b τ (keep tag) ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  obtain ⟨Ccov, hCcov, hCov⟩ := ordinaryWickMarkMass_unary_le_selected_add_covariance_of_admissible
    (D := D) (c₁ := c₁) hb hΓ hB hM hdegree
  let lam := (17 / 16 : ℝ) * (Real.sqrt cΓ / b)
  let U := 4 * jetKernelOneStepSelfConstant * lam ^ 2
  let C₀ := 2 * (6 * b ^ 2 + 5 * b ^ 4) +
    2 * M * b ^ 2 * (1 + ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)
  let Cchild := (Item5InputComponent.all.card : ℝ) * C₀ + 18 * B
  have hU : 0 ≤ U := by unfold U; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hCchild : 0 ≤ Cchild := by unfold Cchild C₀; positivity
  refine ⟨U * Cchild + Ccov, by positivity, ?_⟩
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hκWide hδ hδ₁ hq hsmall hP hQ hPQ hTags t old new s keep hPred tag
  let H : Hist t := fun i => old.history i.val
  let K : Hist t := fun i => new.history i.val
  let ζ := 1 + KernelChart.z H
  let ξ := 1 + KernelChart.z K
  let e := if tag then q else 1
  have he : 0 ≤ e := by cases tag <;> simp [e, hq]
  have ha := (hPQ.2.2.2 t hj).1
  have hb₀ := zero_lt_one.trans_le hb
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOld : old.history t = P.history t := ite_eq_right (Nat.lt_irrefl t)
  have hNew : new.history t = Q.history t := ite_eq_left (Nat.lt_succ_self t)
  obtain ⟨_, hzP, _, _, hShellP⟩ := hP.2.2.2.2.2.2 t hj
  obtain ⟨_, hzQ, _, _, _⟩ := hQ.2.2.2.2.2.2 t hj
  have hζ : (95 / 96 : ℝ) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 97 / 96 := by
    change _ ≤ ‖1 + (old.history t).2‖ ∧ ‖1 + (old.history t).2‖ ≤ _
    rw [hOld]
    exact ratio_norm_bounds (hzP.trans hsmall)
  have hξ : (95 / 96 : ℝ) ≤ ‖ξ‖ := by
    change _ ≤ ‖1 + (new.history t).2‖
    rw [hNew]
    exact (ratio_norm_bounds (hzQ.trans hsmall)).1
  have hζpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ.1
  have hpair : old.paired t = rescalePairing (P.oldPair t) ζ := by
    have he : old.paired t = P.toPrimitive.paired t := ite_eq_right (Nat.lt_irrefl t)
    rw [he]
    change rescalePairing (P.oldPair t) (1 + (P.history t).2) = _
    rw [show 1 + (P.history t).2 = ζ from congrArg (fun h => 1 + h.2) hOld.symm]
  have hBase : Nonempty (JetKernelTreeShellControl (P.oldPair t) κ s c₁ cΓ) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl (P.oldPair t) κWide s c₁ cΓ) := by
        simpa only [t, KernelChart.item5ShellControl, hD] using hShellP
      exact ⟨S.lowerRate hκ hκWide⟩
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl (P.oldPair t) κWide s c₁ cΓ M) := by
        simpa only [t, KernelChart.item5ShellControl, hD] using hShellP
      have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
        Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
      exact ⟨S.shell.lowerRate hκ (hκWide.trans (le_mul_of_one_le_right (hκ.trans hκWide) hRoot))⟩
  obtain ⟨S⟩ := hBase
  have S' : JetKernelTreeShellControl (old.paired t) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) := by
    rw [hpair]
    exact rescalePairing_shellControl S ζ ‖ζ‖ hζpos le_rfl
  have hroot : (25 / 18 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) :=
    Real.le_sqrt_of_sq_le (by linarith [hζ.1])
  have hret : 1 / Real.sqrt (2 * ‖ζ‖) ≤ 18 / 25 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hreserve : (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + lam ≤ 4 / 5 := by
    unfold lam
    linarith only [hret, hdegree]
  have hAct : (if tag then q else δ) ≤ e := by cases tag <;> simp [e, hδ₁]
  have hPredOld := (hPred old (Or.inl rfl) tag).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hAct hB))
  have hLabels := selectedArray_le_of_predecessor P Q j J hj F hb₀ hM hδ₁ hsmall hB he hP hQ hPQ
    (keep tag) (by cases tag <;> simp [keep, e]) hPredOld
  have hSelected := ordinaryUnarySelectedPlacementMass_le_of_shell j P.toPrimitive Q.toPrimitive
    F τ (M * s) (keep tag) hκ hb₀ (mul_nonneg hM hs.le)
    hζ.1 hξ hζ.2 S' (hPredOld.trans_lt ENNReal.ofReal_lt_top) hreserve
  have hSelection : ordinaryUnarySelectedPlacementMass old new t F κ b τ (keep tag) ≤
      ENNReal.ofReal (U * Cchild * e * a t) := by
    refine hSelected.trans ((mul_le_mul' le_rfl hLabels).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hU]
    congr 1
    unfold Cchild C₀
    ring
  have hc := hCov P Q j J hj F tags hκ hκWide hδ hδ₁ hq hsmall hP hQ hPQ hTags tag
    (hPred new (Or.inr rfl) tag)
  refine hc.trans ((add_le_add hSelection le_rfl).trans_eq ?_)
  change ENNReal.ofReal (U * Cchild * e * a t) + ENNReal.ofReal (Ccov * e * a t) =
    ENNReal.ofReal ((U * Cchild + Ccov) * e * a t)
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (mul_nonneg hU hCchild) he) ha)
    (mul_nonneg (mul_nonneg hCcov he) ha)]
  exact congrArg ENNReal.ofReal (by ring)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
