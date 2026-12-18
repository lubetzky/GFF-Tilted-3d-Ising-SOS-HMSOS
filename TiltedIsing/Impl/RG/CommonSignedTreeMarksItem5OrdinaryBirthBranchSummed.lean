-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthSelectedSummed

/-! # The full positive-shell ordinary branching birth on the common cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- The ordinary branching contribution at a positive birth shell costs
one primitive activity. Its selected-child, tree-line and cofactor
contributions all retain the cutoff tag. -/
theorem ordinaryWickMarkMass_branch_birth_le_of_admissible
    {D : KernelChart} {b c₁ cΓ B M : ℝ}
    (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ),
      j + 1 ≤ J → ∀ (F : Item5Cutoff) (tags : Set (Option ℕ))
      {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ} {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      let x := (B + D.item5OrdinaryBranchLocalConstant b M) * δ
      x ≤ 1 → c₁ / cΓ * x ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let old := P.toPrimitive.replaceBefore Q.toPrimitive t
      let new := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let s := infraredScale D.shell t
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
      (∀ (Z : Item5PrimitivePrefix D), Z = old ∨ Z = new → ∀ tag : Bool,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B * (if tag then q else δ))) →
      ∀ tag : Bool, old.ordinaryWickMarkMass new F t false κ b τ (keep tag) ≤
        ENNReal.ofReal (C * (if tag then q else 1) * a t) := by
  obtain ⟨Cchild, hc, hChild⟩ := ordinaryBirthSelectedPlacementMass_sum_le_of_admissible
    (D := D) hb h₁ hΓ hB hM hdegree
  obtain ⟨Ccov, hg, hCov⟩ := ordinaryWickMarkMass_branch_le_child_add_covariance_of_admissible
    (D := D) hb hΓ hB hM hdegree
  refine ⟨Cchild + Ccov, add_nonneg hc hg, ?_⟩
  intro P Q j J hj F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a
    hκ hτ hrate hδ hδ₁ hq hsmall hzδ x hx hsmallBranch hP hQ hPQ hTagsP hTagsQ t X Y s keep hPred tag
  have hchild := hChild P Q j J hj F tags hκ hτ hrate hδ hδ₁ hq hsmall hzδ hx hsmallBranch
    hP hQ hPQ hTagsP hTagsQ hPred tag
  have hcov := hCov P Q j J hj F tags hκ hτ hrate h₁ hδ hδ₁ hq hsmall hzδ hx hsmallBranch
    hP hQ hPQ hTagsQ (hPred Y (Or.inr rfl)) tag
  refine hcov.trans ((add_le_add hchild le_rfl).trans ?_)
  have hact : 0 ≤ (if tag then q else 1) := by cases tag <;> simp [hq]
  have ha := (hPQ.2.2.2 t hj).1
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hc hact) ha) (mul_nonneg (mul_nonneg hg hact) ha)]
  rw [add_mul, add_mul]

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
