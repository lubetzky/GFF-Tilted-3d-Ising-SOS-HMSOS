-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialBranchSummed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialUnarySum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthRemainder

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthCarry

/-! # The ordinary primitive birth through the first fixed remainder -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The initial primitive history switch has the full ordinary marked
mass bound after the first fixed trim. It retains the interaction tag
in the carry and in both Wick sectors on the common cutoff. -/
theorem physical_addressRemainderChange_ordinary_initialBirth_le_of_admissible :
    ∃ κcap : ℝ, 0 < κcap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κcap →
      ∀ {b c₁ cΓ M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∃ C : ℝ, 0 < C ∧ ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (P Q : Item5PrescribedExpansion D) (J : ℕ)
        (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cz Cs δ η q aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ τ → κ + 12 * τ ≤ κWide →
        (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
        0 ≤ δ → δ ≤ 1 → c₁ / cΓ * δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
        D.sampler.Valid D.shell 1 →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
        let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
        let t := infraredScale D.shell 1
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
        ∀ tag : Bool, Item5OrdinaryRow.mass
          (fun r => (X.addressRemainderChange Y 1 r.slot).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b t t ≤
          ENNReal.ofReal (C * (if tag then q else 1) * a 0) := by
  obtain ⟨κcap, hcap, hctor⟩ := physical_addressRemainderChange_ordinary_birth_le_of_predecessor
  refine ⟨κcap, hcap, ?_⟩
  intro κ hκ hκcap b c₁ cΓ M hb h₁ hΓ hM hdegree
  obtain ⟨Ctrim, hCtrim, hctor⟩ := hctor κ hκ hκcap
  obtain ⟨Cbranch, hCbranch, hbranch⟩ :=
    ordinaryWickMarkMass_branch_initialBirth_le_of_admissible hb h₁ hΓ hM hdegree
  let Cunary := 16 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  have hCunary : 0 ≤ Cunary := by unfold Cunary; positivity [jetKernelOneStepSelfConstant_nonneg]
  let Ccarry := 6 * Ctrim + 1
  have hCcarry : 0 < Ccarry := by unfold Ccarry; positivity
  refine ⟨Ccarry + Ctrim * (Cunary + Cbranch), by positivity, ?_⟩
  intro A D P Q J F tags κWide τ bWide ρ Cend Cz Cs δ η q aIn a hτ hwide hrate hbb
    hδ hδ₁ hsmall hq hz hv hP hQ hPQ hTagsQ X Y t keep tag
  let s := infraredScale D.shell 0
  let activity := if tag then q else 1
  have hactivity : 0 ≤ activity := by cases tag <;> simp [activity, hq]
  have ha := (hPQ.2.2.2 0 (Nat.zero_le J)).1
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hPred : Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder 0 r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s ≤
      ENNReal.ofReal (1 * (if tag then q else δ)) := by
    refine (X.addressRemainder_zero_ordinary_mass_le F (b := b) (keep tag) hτ hwide).trans ?_
    by_cases hk : keep tag [none]
    · rw [ite_eq_left hk, one_mul]
      refine (joinedEndpoint_le_of_degree Q.ordinary (zero_le_one.trans hb) hbb hs (κ := κWide)).trans ?_
      cases ht : tag
      · exact hQ.2.1
      · obtain ⟨u, hu, hmem⟩ := hk ht
        exact hTagsQ.1 (List.mem_singleton.mp hu ▸ hmem)
    · rw [ite_eq_right hk]
      exact bot_le
  have hu := P.ordinaryWickMarkMass_unary_initialBirth_le_of_admissible Q J F tags
    hκ.le hτ hwide (zero_lt_one.trans_le hb) hbb hΓ hM hδ₁ hq hdegree hP hQ hPQ hTagsQ tag
  have hbr := hbranch P Q J F tags hκ.le hτ hwide hrate hbb hδ hδ₁ hsmall hq hP hQ hPQ hTagsQ tag
  have hh := hctor b hb A P Q 0 J (Nat.zero_le J) hv F τ tags hδ hδ₁ hq (B := 1)
    zero_le_one hz hP hQ hPQ tag hPred
  simp only [mul_one] at hh
  refine hh.trans ((add_le_add le_rfl (mul_le_mul_right (add_le_add hu hbr) _)).trans ?_)
  change ENNReal.ofReal (Ccarry * activity * a 0) +
      ENNReal.ofReal Ctrim *
        (ENNReal.ofReal (Cunary * activity * a 0) + ENNReal.ofReal (Cbranch * activity * a 0)) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hCtrim.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (Ccarry + Ctrim * (Cunary + Cbranch)) * activity * a 0
  exact le_of_eq (by ring)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
