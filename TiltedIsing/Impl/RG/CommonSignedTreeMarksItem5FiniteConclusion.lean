-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteReadouts
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MarkedProductionAssembly

import Mathlib.Tactic

/-! # Finite marked bounds at the reserves of the item 5 contract -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The finite marked conclusion uses the actual four weighted reads of
the two prescribed expansions. The smaller displayed weights are chosen
from the already controlled outgoing weights before choosing the source
order. -/
theorem KernelChart.item5WeightedFinite_of_valid (D : KernelChart)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) :
    0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
    0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
    ∃ κ κWide b bWide δ₀ η₀ τ : ℝ,
      0 < κ ∧ Real.sqrt 2 * κ ≤ κWide ∧ κWide ≤ κ₀ ∧
      0 < τ ∧ 12 * (Real.sqrt 2 * κ + τ) ≤ κWide ∧
      1 ≤ b ∧ 2 * b ≤ bWide ∧ (2 : ℝ) ^ (5 / 2 : ℝ) * b ≤ bWide ∧
      0 < δ₀ ∧ max δ₀ (Cz * δ₀ ^ 2) ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
      0 < η₀ ∧
      ∀ m : ℕ, 0 < m → ∃ Cₘ : ℝ, 0 < Cₘ ∧
        ∀ (X Y : Item5PrescribedExpansion D) (δ η : ℝ) (j : ℕ) (aIn : ℝ) (a : ℕ → ℝ),
          0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
          X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
          Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
          X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a j →
          let κOut := Real.sqrt 2 * κ
          let bOut := (2 : ℝ) ^ (5 / 2 : ℝ) * b
          X.WeightedMarkedBounds Y κOut κWide bOut bWide τ Cₘ η m j aIn a ∧
          X.FiniteReconstruction Y m j := by
  intro h₁ hΓ hM hκ₀ hℓ₀ hℓ hρ hCend hCz hCs
  obtain ⟨rate, τ, degree, ε, hrate, hτ, hspace, hdegree, hε, hRead⟩ :=
    Item5PrescribedExpansion.weightedMarkedBounds_of_admissible D
      h₁ hΓ hCz (zero_le_one.trans hM) hρ hCend.le hCs.le hκ₀ hℓ₀ hℓ hValid
  let scale := (2 : ℝ) ^ (5 / 2 : ℝ)
  have hs : 0 < scale := by unfold scale; positivity
  have hs₂ : 2 ≤ scale := by
    unfold scale
    calc
      (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hs₈ : scale ≤ 8 := by
    unfold scale
    calc
      _ ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by norm_num
  let κ := rate / Real.sqrt 2
  let b := degree / scale
  have hκ : 0 < κ := by unfold κ; positivity
  have hκeq : Real.sqrt 2 * κ = rate := by unfold κ; field_simp
  have hb : 1 ≤ b := (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hs₈.trans hdegree)
  have hbeq : scale * b = degree := by unfold b; field_simp
  have hbsmall : 2 * b ≤ 2 * degree :=
    mul_le_mul_of_nonneg_left (by
      rw [← hbeq]
      exact le_mul_of_one_le_left (zero_le_one.trans hb) (one_le_two.trans hs₂))
      (by norm_num)
  let β := min (1 / 96 : ℝ) (1 - (2 : ℝ) ^ (-(2 * ℓ)))
  have hβ : 0 < β := lt_min (by norm_num)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
  let δ₀ := min ε (min β (β / (Cz + 1)))
  have hδ₀ : 0 < δ₀ := by unfold δ₀; positivity
  have hδε : δ₀ ≤ ε := min_le_left ..
  have hδβ : δ₀ ≤ β := (min_le_right ..).trans (min_le_left ..)
  have hδz : Cz * δ₀ ^ 2 ≤ β := by
    have hδ₁ : δ₀ ≤ 1 := hδβ.trans ((min_le_left .. : β ≤ 1 / 96).trans (by norm_num))
    have hC := (le_div_iff₀ (by positivity : 0 < Cz + 1)).mp
      ((min_le_right ..).trans (min_le_right ..) : δ₀ ≤ β / (Cz + 1))
    have hC' : Cz * δ₀ ≤ β := by nlinarith only [hC, hδ₀.le]
    rw [pow_two, ← mul_assoc]
    exact (mul_le_mul hC' hδ₁ hδ₀.le hβ.le).trans_eq (mul_one _)
  refine ⟨κ, κ₀, b, 2 * degree, δ₀, 1, τ, hκ, ?_, le_rfl, hτ, ?_, hb, hbsmall,
    ?_, hδ₀, max_le hδβ hδz, zero_lt_one, ?_⟩
  · rw [hκeq]
    linarith only [hspace, hrate.le, hτ.le]
  · rw [hκeq]
    linarith only [hspace, hτ.le]
  · change scale * b ≤ 2 * degree
    rw [hbeq]
    linarith only [hdegree]
  intro m hm
  obtain ⟨C, hC, read⟩ := hRead m hm
  refine ⟨C, hC, ?_⟩
  intro X Y δ η j aIn a hδ hδsmall hη hη₁ hX hY hDiff
  have hW := read X Y j hδ (hδsmall.trans hδε) hη hη₁ hX hY hDiff
  refine ⟨?_, X.finiteReconstruction_of_valid Y hValid m j⟩
  simpa only [hκeq, ← hbeq] using hW

end TiltedIsing.Impl.RG.Packet3
