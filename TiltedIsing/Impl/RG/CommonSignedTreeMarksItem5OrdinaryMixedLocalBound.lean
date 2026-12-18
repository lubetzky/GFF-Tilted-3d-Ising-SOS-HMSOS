-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySineLocalBound

/-! # Selected local forcing on both ordinary charts -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The original ordinary trim's local forcing is uniform over mixed
chronological cursors and retains the tagged endpoint activity. -/
theorem ordinaryMixedLocalCarry_le_of_admissible (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b →
      ∃ C : ℝ, 0 < C ∧
        ∀ {X Y : Item5PrescribedExpansion D}
          {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η q : ℝ} {J : ℕ},
          X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
          ∀ tags : Set (Option ℕ),
            X.OrdinaryEndpointBudget κWide bWide J tags q →
            Y.OrdinaryEndpointBudget κWide bWide J tags q →
            0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 →
            ∀ (cursor : ℕ) (F : Item5Cutoff) (j : ℕ), j ≤ J →
              D.sampler.Valid D.shell (j + 1) → ∀ tag : Bool,
              let Z := X.toPrimitive.replaceBefore Y.toPrimitive cursor
              let keep : List (Option ℕ) → Prop :=
                if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
              let t := infraredScale D.shell (j + 1)
              Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 j
                (Z.ordinaryLocalCarryMass j keep)) κ b t t ≤
                  ENNReal.ofReal (C * (if tag then q else δ)) := by
  cases hD : D.loc
  · refine ⟨1, zero_lt_one, fun κ _ _ b _ => ⟨1, zero_lt_one, ?_⟩⟩
    intro X Y κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η q J hX hY
      tags hTX hTY hδ hq hsmall cursor F j hj hv tag Z keep t
    simp only [Z.ordinaryLocalCarry_probeMass_taylor_eq_zero hD, Item5OrdinaryRow.mass,
      mul_zero, ite_self, tsum_zero, zero_le]
  · obtain ⟨cap, hcap, h⟩ :=
      Item5PrimitivePrefix.ordinaryLocalCarry_sine_probeMass_le_of_activity hD
    refine ⟨cap, hcap, fun κ hκ hk b hb => ?_⟩
    obtain ⟨C, hC, h⟩ := h κ hκ hk b hb
    refine ⟨C, hC, ?_⟩
    intro X Y κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η q J hX hY
      tags hTX hTY hδ hq hsmall cursor F j hj hv tag Z keep t
    let P := X.replaceBefore Y cursor
    have he : P.toPrimitive = Z := X.toPrimitive_replaceBefore Y cursor
    have hP := (admissible_replaceBefore hX hY cursor).2.2.2.2.2.2 j hj
    have hTag := (ordinaryEndpointBudget_replaceBefore hTX hTY cursor).2 j hj
    have hz : ‖(Z.history j).2‖ ≤ 1 / 96 := by
      rw [← he]
      exact hP.2.1.trans hsmall
    have hact : keep [some j] → ‖(Z.history j).1‖ ≤ if tag then q else δ := by
      rw [← he]
      intro hs
      cases tag
      · exact hP.1
      · have hs' : some j ∈ tags := by simpa [keep] using hs
        exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hTag hs')
    exact h Z j F keep (if tag then q else δ) (by cases tag <;> assumption) hz hact hv

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
