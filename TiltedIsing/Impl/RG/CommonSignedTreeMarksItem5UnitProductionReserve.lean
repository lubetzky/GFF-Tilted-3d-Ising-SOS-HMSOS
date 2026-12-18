-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProductionLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionBound

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChronologicalMemory
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors
import Mathlib.Tactic

/-! # A common reserve for fixed-unit production exhaustion -/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The actual fixed-edge unit read on each admissible expansion is the
limit of its common-cutoff read. The thresholds precede the unit birth,
edge, depth and prescribed data. -/
theorem KernelChart.item5UnitProduction_of_valid (D : KernelChart)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    {c₁ cΓ Cz M ρ Cend Cs κ₀ ℓ : ℝ}
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz) (hM : 0 ≤ M)
    (hρ : 0 < ρ) (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs) (hκ₀ : 0 < κ₀)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) :
    ∃ κWide bWide ε : ℝ, 0 < κWide ∧ κWide ≤ κ₀ ∧ 0 ≤ bWide ∧ 0 < ε ∧
      ∀ (P : Item5PrescribedExpansion D) {δ η : ℝ} {J : ℕ},
        0 ≤ δ → δ ≤ ε → 0 ≤ η →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        let X := P.toPrimitive
        ∀ j ≤ J, ∀ k ≤ j, ∀ e v w v' w',
          Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.unit k e v w v' w'))
            Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.unit k e v w v' w'))) := by
  open Item5PrescribedExpansion in
  obtain ⟨cap, hcap, hUnit⟩ :=
    tendsto_unit_of_admissible_and_ordinaryCutoff D h₁.le hΓ hM hValid
  let κWide := min κ₀ (12 * cap)
  have hWide : 0 < κWide := lt_min hκ₀ (by positivity)
  obtain ⟨κ, τ, b, ε, B₀, hκ, hτ, hspace, hb₈, hε, hB₀, hdegree, hPred⟩ :=
    Item5PrescribedExpansion.sourceRemainder_commonPredecessors_of_admissible D
      h₁ hΓ hCz hM hρ hCend hCs hWide hℓ₀ hℓ hValid
  have hκcap : κ ≤ cap := by
    have h := min_le_right κ₀ (12 * cap)
    linarith only [h, hspace, hτ.le]
  have hLine : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide := by
    have hs : Real.sqrt (Real.sqrt 2) ≤ (2 : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩⟩
    exact (mul_le_mul_of_nonneg_left hs (add_nonneg hκ.le hτ.le)).trans
      (by linarith only [hspace, hκ.le, hτ.le])
  let β := 1 - (2 : ℝ) ^ (-(2 * ℓ))
  have hβ : 0 < β := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [hℓ₀]))
  let ε' := min ε (min 1 (β / (Cz + 1)))
  have hε' : 0 < ε' := by unfold ε'; positivity
  have hε'ε : ε' ≤ ε := min_le_left ..
  have hb : 1 ≤ b := (by norm_num : (1 : ℝ) ≤ 8).trans hb₈
  have hbb : b ≤ 2 * b := by linarith only [hb]
  have hwide : κ + 12 * τ ≤ κWide := by linarith only [hspace, hκ.le]
  refine ⟨κWide, 2 * b, ε', hWide, min_le_left .., by linarith only [hb], hε', ?_⟩
  intro P δ η J hδ hδε' hη hP X j hj k _ e v w v' w'
  have hδε := hδε'.trans hε'ε
  have hδ₁ : δ ≤ 1 := hδε'.trans ((min_le_right ..).trans (min_le_left ..))
  have hδβ : δ ≤ β / (Cz + 1) := hδε'.trans ((min_le_right ..).trans (min_le_right ..))
  have hℓsmall : Cz * δ ^ 2 ≤ β := by
    have h := (le_div_iff₀ (by positivity : 0 < Cz + 1)).mp hδβ
    calc
      _ = (Cz * δ) * δ := by ring
      _ ≤ β * 1 := mul_le_mul (by linarith only [h, hδ]) hδ₁ hδ hβ.le
      _ = _ := mul_one _
  obtain ⟨E, ET, _, _, S, ST, _, _, pred⟩ := hPred 0
  let tags : Set (Option ℕ) := ∅
  have hTag : P.OrdinaryEndpointBudget κWide (2 * b) J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  let hDiff := Item5PrescribedExpansion.self_differenceBudget P κWide (2 * b) ρ c₁ cΓ M η J
  have hAt n (hn : n ≤ J) F :=
    pred P P J F tags hδ hδε le_rfl hη hP hP hDiff hTag hTag none n (Nat.zero_le n) hn false
  have hOrd n (hn : n ≤ J) F :=
    ((hAt n hn F).2.2.1 X (.inl rfl)).1
  obtain ⟨_, hsmall, hzδ, hU, hLam, _, _⟩ := (hAt 0 (Nat.zero_le J) Item5Cutoff.empty).2.2.2
  let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
  have hUp : U ≤ max 1 (max (B₀ + D.item5OrdinaryBranchLocalConstant b M)
      ((Item5InputComponent.all.card : ℝ) * (B₀ + D.item5OrdinaryBranchLocalConstant b M))) :=
    max_le_max_left 1 (le_max_left ..)
  have hUδ : U * δ ≤ 1 := (mul_le_mul_of_nonneg_right hUp hδ).trans hU
  have hLamδ : c₁ / cΓ * (U * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUp hδ) (div_nonneg h₁.le hΓ.le)).trans hLam
  have hBranch : c₁ / cΓ * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hδ)
      (div_nonneg h₁.le hΓ.le)).trans hLamδ
  have hA := P.ordinaryProductionPretrim_le_of_admissible_and_predecessor hP hκ.le hτ.le
    hwide hLine hb hbb h₁ hΓ hδ hδ₁ hB₀ hsmall hzδ hdegree hBranch (fun n hn F => by
      simpa only [Bool.false_eq_true, false_implies, ite_false] using hOrd n hn F)
  exact hUnit κ hκ hκcap P k e v w hP hτ.le hwide hLine hb hbb (zero_le_one.trans hB₀)
    hδ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall hUδ hLamδ
    (fun n hn F => by simpa only [Bool.false_eq_true, false_implies, ite_false] using hOrd n hn F)
    hA j hj v' w'

end TiltedIsing.Impl.RG.Packet3
