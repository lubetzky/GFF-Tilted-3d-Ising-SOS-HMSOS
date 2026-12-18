-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialBranchColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthCovarianceSeries

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialBranchColor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import Mathlib.Tactic

/-! # All arities of the ordinary covariance birth at shell zero -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The full ordinary branching birth at shell zero on the original
cutoff. Both the line marks and signed cofactor marks retain the
required initial endpoint activity. -/
theorem ordinaryWickMarkMass_branch_initialBirth_le_of_admissible
    {b c₁ cΓ M : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ η q aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → 0 ≤ q →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      ∀ tag : Bool, X.ordinaryWickMarkMass Y F 0 false κ b τ (keep tag) ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a 0) := by
  have hb₀ := zero_lt_one.trans_le hb
  obtain ⟨C, hC, hsum⟩ := item5_ordinaryCovariance_series_le_of_massSlices hb₀ hΓ hdegree
  refine ⟨C, hC, ?_⟩
  intro D P Q J F tags κ κWide τ bWide ρ Cend Cz Cs δ η q aIn a
    hκ hτ hwide hrate hbb hδ hδ₁ hsmall hq hP hQ hPQ hTags X Y keep tag
  let s := infraredScale D.shell 0
  let u := if tag then q else δ
  let keepChild (r : ℕ) (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → keep tag ts
  let B (r : ℕ) (p i : Fin (r + 2)) (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
    initialBirthChildSlice Y F κ τ b (keepChild r p i) n l
  have hu : 0 ≤ u := by cases tag <;> assumption
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hrate₀ : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) :=
    mul_nonneg (add_nonneg hκ hτ) (Real.sqrt_nonneg _)
  obtain ⟨ha, _, _, hrel⟩ := hPQ.2.2.2 0 (Nat.zero_le J)
  have hP₀ := KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
    (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hQ₀ := KernelChart.item5ShellControl_initial_lowerRate hrate₀ hrate
    (hQ.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hB (r : ℕ) (p i : Fin (r + 2)) :
      (∑' n, ∑ l, B r p i n l) ≤ ENNReal.ofReal (if i = p then u else δ) := by
    unfold B
    rw [initialBirthChildSlice_sum Y F κ τ b (keepChild r p i)]
    refine (Y.addressRemainder_zero_ordinary_mass_le F (b := b) (keepChild r p i) hτ hwide).trans ?_
    by_cases hk : keepChild r p i [none]
    · rw [ite_eq_left hk]
      have hm := joinedEndpoint_le_of_degree Q.ordinary (zero_le_one.trans hb) hbb hs (κ := κWide)
      refine hm.trans ?_
      by_cases hi : i = p
      · rw [ite_eq_left hi]
        cases ht : tag
        · simpa only [u, ht, Bool.false_eq_true, ite_false] using hQ.2.1
        · have hk' := hk hi ht
          obtain ⟨k, hk', hmem⟩ := hk'
          simpa only [u, ht, ite_true] using hTags.1 (List.mem_singleton.mp hk' ▸ hmem)
      · rw [ite_eq_right hi]
        exact hQ.2.1
    · rw [ite_eq_right hk]
      exact bot_le
  rw [X.ordinaryWickMarkMass_branch_eq_tsum_arity Y F 0 κ b τ (keep tag)]
  refine (ENNReal.tsum_le_tsum (fun r => ?_)).trans
    ((hsum s c₁ δ u (a 0) hs h₁ hδ hδ₁ hsmall hu ha B hB).trans ?_)
  · refine (P.ordinaryWickMarkMassAtArity_initialBirth_le_covariancePlacement Q hP.1 hQ.1
      F r κ b τ (keep tag)).trans ?_
    apply ENNReal.tsum_le_tsum
    intro W
    exact P.ordinaryInitialBirthCovariance_color_le_of_shell Q hP.1 hQ.1 hκ hτ hb₀
      hP₀ hQ₀ (hrel.lowerRate hrate) ha h₁ hΓ hM W F tags tag
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ ha
    apply mul_le_mul_of_nonneg_left _ hC.le
    cases tag
    · exact hδ₁
    · exact le_rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
