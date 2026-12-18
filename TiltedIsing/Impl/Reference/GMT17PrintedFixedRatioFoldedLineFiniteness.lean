-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineBirth
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioLineBirthMass
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioInheritedCarry
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutSuffix
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Absolute ordinary roots on the folded line schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The complete normalized fast family has finite norm on the receiving
scale at each cut, including the unnormalized terminal family at `ν = 1`.
All bounds use the same reserve for the ordinary input and the two cut sides. -/
theorem printedFixedRatioFoldedLineCut_finiteData (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧
        (∀ ν : ℂ, ‖ν - 1‖ ≤ 1 / 96 →
          (2 * ‖ν‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1) ∧
        ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
        ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
          (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
          (c₁ / cΓ) * (2 * A * η) ≤ 1 ∧
          ∀ fresh cut j : ℕ,
            let S := printedFixedRatioFoldedLineCut D a w z fresh cut
            let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
            let U := S.input ζ j
            let l := j + 1
            let s := infraredScale D l
            let g := S.pair l
            (∀ i, ((S.inherit ζ j).term i).IsIrrelevant) ∧
            Nonempty (JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
            (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal (A * η) ∧
            ∀ ν : ℂ, ‖ν - 1‖ ≤ 1 / 96 →
              (∑' i, (printedFixedRatioLineRaw U g ν i).normAt κ b (infraredScale D (l + 1))) < ⊤ := by
  obtain ⟨cap, c₁, cΓ, hc, h₁, hΓ, H⟩ := printedFixedRatioFoldedLineSchedule_joinedMass D
  refine ⟨cap, c₁, cΓ, hc, h₁, hΓ, ?_⟩
  intro κ hκ hk
  obtain ⟨bP, hbP, H⟩ := H κ hκ hk
  obtain ⟨bG, hbG, hGram, _⟩ := jetFlow_choose_degree 1 cΓ
  refine ⟨max bP bG, hbP.trans (le_max_left _ _), ?_⟩
  intro b hb
  have hb' := (le_max_left bP bG).trans hb
  have hbPos := zero_lt_one.trans_le (hbP.trans hb')
  obtain ⟨A, r, hA, hr, H⟩ := H b hb'
  let lam := c₁ / cΓ
  let C := 1 + lam * (2 * A)
  have hlam : 0 < lam := div_pos h₁ hΓ
  have hC : 0 < C := by dsimp only [C]; positivity
  have hRes (ν : ℂ) (hν : ‖ν - 1‖ ≤ 1 / 96) :
      (2 * ‖ν‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hd := jetSharp_normalization_reserve ν hν
    have hh := div_le_div_of_nonneg_left (Real.sqrt_nonneg cΓ) (zero_lt_one.trans_le hbG)
      ((le_max_right bP bG).trans hb)
    linarith only [hd, (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 4)).trans hGram]
  refine ⟨A, min r C⁻¹, hA, lt_min hr (inv_pos.mpr hC), hRes, ?_⟩
  intro η hη hε a w z ha hw hz
  have hSmall : lam * (2 * A * η) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hC.le
    rw [mul_inv_cancel₀ hC.ne'] at h
    dsimp only [C] at h
    nlinarith only [h, hη]
  refine ⟨hSmall, ?_⟩
  intro fresh cut j S ζ U l s g
  let θ (l : ℕ) : ℂ := if l < cut then 1 else 0
  have hθ (l : ℕ) : ‖θ l‖ ≤ 1 := by dsimp only [θ]; split_ifs <;> simp
  obtain ⟨hI, hM, ⟨G⟩⟩ :=
    H η hη (hε.trans (min_le_left _ _)) a w z ha hw hz θ hθ fresh j
  refine ⟨hI, ⟨G⟩, hM, ?_⟩
  intro ν hν
  have hν0 : ν ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hν
    norm_num at hν
  have hRes' := hRes ν hν
  rw [Real.rpow_neg (by positivity), ← one_div, ← Real.sqrt_eq_rpow] at hRes'
  have hSmall' : lam * (A * η) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hA.le hη]) hlam.le).trans hSmall
  have hNorm :=
    normalizedFast_receivingNorm_le D l U g G hκ.le hbPos ν hν0 hν hRes'
      (mul_nonneg hA.le hη) hSmall' hM
  have he : printedFixedRatioLineRaw U g ν =
      fun i : PrintedFastIx U.Ix => ((U.contract g).term (.inr i)).normalize ν := by
    funext i
    cases i <;> rfl
  rw [he]
  exact hNorm.trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.Reference.GMT17Printed
