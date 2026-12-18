-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialRootedCount

/-! # Uniform geometric entropy for merged partial matchings

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Net encoding and matching-fiber entropy are combined
on actual partial patterns without a common extending reference tiling.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical

/-- The source geometric entropy estimate on the full merged partial
carrier. All constants precede periods, scales, size, and root. -/
theorem partialMarkedUnionPatterns_entropy :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ κ d : ℝ) (s : ℕ)
      (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ l → 64*l ≤ R → l ≤ flatTorusSystole n Θ₁ Θ₂ →
      0 ≤ δ → δ*l^2 ≤ 1 → 0 ≤ d → d*l^2 ≤ 1 → 0 ≤ κ → 12*κ ≤ 1 →
      Finite (partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d 2 s root) ∧
      (Nat.card (partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d 2 s root) : ℝ) ≤
        729*Real.exp (C*(l⁻¹^2+l/R+(δ+d)*l^2+(flatTorusSystole n Θ₁ Θ₂)⁻¹+
          sixUnionEntropy (12*κ))*s) := by
  refine ⟨1000000000000,by norm_num,?_⟩
  intro n Θ₁ Θ₂ l R δ κ d s root hl hR hsys hδ hδl hd hdl hκ hκone
  have hlpos : 0 < l := by linarith
  have hRp : 0 < R := by nlinarith
  obtain ⟨N⟩ := exists_flatTorusNet n Θ₁ Θ₂ hlpos
  obtain ⟨hfin,hcount⟩ := partialMarkedUnionPatterns_count_of_budgets s root N hl hsys hR
    hδ hδl hd hdl (by norm_num : (0 : ℝ) ≤ 2) hκ (by nlinarith)
  refine ⟨hfin,hcount.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))⟩
  have hM : (partialMarkedCellBudget l 2 s : ℝ) ≤ 4100*l⁻¹^2*(s : ℝ) := by
    have hh : (partialMarkedCellBudget l 2 s : ℝ) ≤ (2000*2+100)*(s : ℝ)/l^2 :=
      Nat.floor_le (by positivity)
    convert hh using 1 <;> ring
  have hK : (partialMarkedFineBudget l R δ d 2 s : ℝ) ≤
      12000000*(l/R+(δ+d)*l^2)*(s : ℝ) := by
    have hh : (partialMarkedFineBudget l R δ d 2 s : ℝ) ≤
        4000000*(2+1)*(l/R+(δ+d)*l^2)*(s : ℝ) := Nat.floor_le (by positivity)
    convert hh using 1 <;> ring
  have he : 0 ≤ sixUnionEntropy (12*κ) := sixUnionEntropy_nonneg (by positivity) hκone
  have hx : 0 ≤ l⁻¹^2 := sq_nonneg _
  have hy : 0 ≤ l/R+(δ+d)*l^2 := by positivity
  have hz : 0 ≤ (flatTorusSystole n Θ₁ Θ₂)⁻¹ := inv_nonneg.mpr (flatTorusSystole_pos _ _ _).le
  have hδbase : d+2*δ ≤ 2*(l/R+(δ+d)*l^2) := by
    have hl2 : 1 ≤ l^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hl2 (add_nonneg hδ hd)
    have hr : 0 ≤ l/R := by positivity
    nlinarith
  have hδmass := mul_le_mul_of_nonneg_right hδbase (Nat.cast_nonneg s)
  have hcoef : 21003948*4100*l⁻¹^2 +
      128*12000000*(l/R+(δ+d)*l^2)+72*sixUnionEntropy (12*κ)+
      24*(flatTorusSystole n Θ₁ Θ₂)⁻¹+12*(l/R+(δ+d)*l^2) ≤
      1000000000000*(l⁻¹^2+l/R+(δ+d)*l^2+(flatTorusSystole n Θ₁ Θ₂)⁻¹+
        sixUnionEntropy (12*κ)) := by nlinarith
  have hmass := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg s)
  simp only [div_eq_mul_inv,show (6 : ℝ)*2 = 12 by norm_num] at hK hmass hδmass ⊢
  nlinarith

end
end TiltedIsing.Impl.RG

