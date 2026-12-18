-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicUnions

/-! # Periodic enumeration with the net scale below the systole

The counting argument in the proof of Lemma 3.9 [`lem:periodic-unions`] only needs the net scale l,
rather than the ball radius R, below the systole. This helper exposes
that dependence for the unrestricted-radius mixed torus clause.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Periodic enumeration from the actual net-scale hypothesis. -/
theorem periodicUnions_of_netScale :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (l R δ κ : ℝ) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ l → l ≤ R / C → l ≤ flatTorusSystole n Θ₁ Θ₂ →
      δ * l ^ 2 ≤ 1 → 0 ≤ κ → κ ≤ 1 →
      Finite (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) ∧
      (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
        729 * Real.exp (C * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
          (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) * (s : ℝ)) := by
  refine ⟨50000000100, by norm_num, ?_⟩
  intro n Θ₁ Θ₂ l R δ κ s root hl hlR hsys hδl hκ hκone
  by_cases hδ : 0 ≤ δ
  · have hlpos : 0 < l := by linarith
    have hlarge : 50000000100 * l ≤ R := by
      have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 50000000100)).mp hlR
      nlinarith
    have hRpos : 0 < R := by nlinarith
    obtain ⟨N⟩ := exists_flatTorusNet n Θ₁ Θ₂ hlpos
    obtain ⟨hfinite, hsupport⟩ := periodicSixUnionSupport_count (R := R) (δ := δ) s root N hl hsys
      (by linarith) hδ hδl
    letI := hfinite
    obtain ⟨hcodes, hcount⟩ := periodicCombinedCodes_count n Θ₁ Θ₂ R δ κ s root hκ hκone
    letI := hcodes
    have hinj := periodicSixUnionPatternCode_injective (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      (R := R) (δ := δ) (κ := κ) (s := s) (root := root)
    refine ⟨Finite.of_injective _ hinj, ?_⟩
    have hnat := Nat.card_le_card_of_injective _ hinj
    have hc : (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) : ℝ) ≤
        Nat.card (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) := by exact_mod_cast hnat
    have hbase : 0 ≤ l⁻¹ ^ 2 + l / R + δ * l ^ 2 := by positivity
    have hent := sixUnionEntropy_nonneg hκ hκone
    have hδbase : δ ≤ l⁻¹ ^ 2 + l / R + δ * l ^ 2 := by
      have hl2 : 1 ≤ l ^ 2 := by nlinarith
      nlinarith [sq_nonneg l⁻¹, show 0 ≤ l / R by positivity]
    have hinv : 0 ≤ (flatTorusSystole n Θ₁ Θ₂)⁻¹ :=
      inv_nonneg.mpr (flatTorusSystole_pos n Θ₁ Θ₂).le
    have hex : 50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) +
        (72 * sixUnionEntropy κ * s + 24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) ≤
        50000000100 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
          (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) * (s : ℝ) := by
      simp only [div_eq_mul_inv]
      have hh : 50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) +
          72 * sixUnionEntropy κ + 24 * (flatTorusSystole n Θ₁ Θ₂)⁻¹ + 6 * δ ≤
          50000000100 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2 +
            (flatTorusSystole n Θ₁ Θ₂)⁻¹ + sixUnionEntropy κ) := by
        simp only [div_eq_mul_inv] at hδbase hbase ⊢
        nlinarith
      simp only [div_eq_mul_inv] at hh
      nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (s : ℝ) by positivity)]
    calc
      _ ≤ (Nat.card (PeriodicCombinedCodes n Θ₁ Θ₂ R δ κ s root) : ℝ) := hc
      _ ≤ _ := hcount
      _ ≤ Real.exp (50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * (s : ℝ)) * 729 *
          Real.exp (72 * sixUnionEntropy κ * s +
            24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by gcongr
      _ = 729 * Real.exp (50000000000 * (l⁻¹ ^ 2 + l / R + δ * l ^ 2) * (s : ℝ) +
          (72 * sixUnionEntropy κ * s +
            24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s)) := by
        simp only [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by norm_num)
  · have hempty : IsEmpty (periodicSixUnionPatterns n Θ₁ Θ₂ R δ κ s root) := by
      refine ⟨fun W => ?_⟩
      obtain ⟨p, _⟩ := W.property
      have hspos : 0 < (s : ℝ) := by exact_mod_cast s.pos
      have hn : δ < 0 := lt_of_not_ge hδ
      have hh := (Nat.cast_nonneg p.remainder.card).trans p.remainder_le
      nlinarith
    letI := hempty
    exact ⟨inferInstance, by simp only [Nat.card_of_isEmpty, Nat.cast_zero]; positivity⟩
end
end TiltedIsing.Impl.Lozenge
