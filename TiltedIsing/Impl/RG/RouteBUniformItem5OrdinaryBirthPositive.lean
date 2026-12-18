-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnary
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthBranchSummed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthRemainder

import Mathlib.Tactic

public import TiltedIsing.Impl.RG.RouteBUniformItem5OrdinaryBirthCarry

/-! # The positive-shell ordinary primitive birth through the fixed trim -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- The chronological ordinary birth at every positive shell, including
the local and ratio carry and all unary and branching placements. The
sampler is applied on the same common cutoff with the original tag. -/
theorem physical_addressRemainderChange_ordinary_positiveBirth_le_of_admissible :
    ∃ κcap : ℝ, 0 < κcap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κcap →
      ∀ {b c₁ cΓ B M : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ B → 0 ≤ M →
      4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∃ C : ℝ, 0 < C ∧ ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
        j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
        {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
        0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
        0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
        x ≤ 1 → c₁ / cΓ * x ≤ 1 →
        D.sampler.Valid D.shell (j + 2) →
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
        P.OrdinaryEndpointBudget κWide bWide J tags q →
        Q.OrdinaryEndpointBudget κWide bWide J tags q →
        let t := j + 1
        let old := P.toPrimitive.replaceBefore Q.toPrimitive t
        let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
        let s := infraredScale D.shell t
        let s' := infraredScale D.shell (t + 1)
        let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
        (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
          Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
            ENNReal.ofReal (B * (if tag then q else δ))) →
        ∀ tag : Bool, Item5OrdinaryRow.mass
          (fun r => (old.addressRemainderChange new (t + 1) r.slot).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s' s' ≤
          ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  obtain ⟨κcap, hcap, hctor⟩ := physical_addressRemainderChange_ordinary_birth_le_of_predecessor
  refine ⟨κcap, hcap, ?_⟩
  intro κ hκ hκcap b c₁ cΓ B M hb h₁ hΓ hB hM hdegree A D
  obtain ⟨Ctrim, hCtrim, hctor⟩ := hctor κ hκ hκcap
  obtain ⟨Cunary, hCunary, hunary⟩ :=
    ordinaryWickMarkMass_unary_birth_le_of_admissible (D := D) (c₁ := c₁) hb hΓ hB hM hdegree
  obtain ⟨Cbranch, hCbranch, hbranch⟩ :=
    ordinaryWickMarkMass_branch_birth_le_of_admissible (D := D) hb h₁ hΓ hB hM hdegree
  let Ccarry := 6 * Ctrim * B + 1
  have hCcarry : 0 < Ccarry :=
    add_pos_of_nonneg_of_pos (by positivity : 0 ≤ 6 * Ctrim * B) zero_lt_one
  refine ⟨Ccarry + Ctrim * (Cunary + Cbranch), by positivity, ?_⟩
  intro P Q j J hj F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hτ hrate hδ hδ₁ hq hsmall hzδ x hx hx' hv hP hQ hPQ hTagsP hTagsQ t old new s s' keep hPred tag
  have hTwo : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hRoot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) :=
    Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hTwo)
  have hκWide : κ ≤ κWide := (le_add_of_nonneg_right hτ).trans
    ((le_mul_of_one_le_right (add_nonneg hκ.le hτ) hRoot).trans hrate)
  let e := if tag then q else 1
  have he : 0 ≤ e := by cases tag <;> simp [e, hq]
  have ha := (hPQ.2.2.2 t hj).1
  have hu := hunary P Q j J hj F tags hκ.le hκWide hδ hδ₁ hq hsmall
    hP hQ hPQ hTagsQ hPred tag
  have hbr := hbranch P Q j J hj F tags hκ.le hτ hrate hδ hδ₁ hq hsmall hzδ hx hx'
    hP hQ hPQ hTagsP hTagsQ hPred tag
  have hh := hctor b hb A P Q t J hj hv F τ tags hδ hδ₁ hq hB hsmall hP hQ hPQ tag
    (hPred old (Or.inl rfl) tag)
  refine hh.trans ((add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add hu hbr))).trans ?_)
  change ENNReal.ofReal (Ccarry * e * a t) +
      ENNReal.ofReal Ctrim *
        (ENNReal.ofReal (Cunary * e * a t) + ENNReal.ofReal (Cbranch * e * a t)) ≤ _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hCtrim.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
