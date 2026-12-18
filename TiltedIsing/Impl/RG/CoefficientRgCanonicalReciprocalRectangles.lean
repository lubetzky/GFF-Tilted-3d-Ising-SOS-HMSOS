-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusSpectralCounting
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Centered cells in a shifted diagonal reciprocal grid -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Metric Set
open scoped Function

/-- The closed reciprocal rectangle of mesh widths `a,b` centered at `c`.
The closed faces supply exact reflection symmetry, with null overlaps
between adjacent cells (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def coefficientRgReciprocalRectangle (a b : ℝ) (c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc (c.1 - a / 2) (c.1 + a / 2) ×ˢ Icc (c.2 - b / 2) (c.2 + b / 2)

theorem coefficientRgReciprocalRectangle_isCompact (a b : ℝ) (c : ℝ × ℝ) :
    IsCompact (coefficientRgReciprocalRectangle a b c) :=
  isCompact_Icc.prod isCompact_Icc

theorem coefficientRgReciprocalRectangle_reflect (a b : ℝ) (c x : ℝ × ℝ) :
    c + (-x) ∈ coefficientRgReciprocalRectangle a b c ↔
      c + x ∈ coefficientRgReciprocalRectangle a b c := by
  simp only [coefficientRgReciprocalRectangle, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem coefficientRgReciprocalRectangle_measureReal
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ × ℝ) :
    volume.real (coefficientRgReciprocalRectangle a b c) = a * b := by
  rw [coefficientRgReciprocalRectangle, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, Real.volume_Icc, Real.volume_Icc]
  simp [show c.1 + a / 2 - (c.1 - a / 2) = a by ring,
    show c.2 + b / 2 - (c.2 - b / 2) = b by ring, ha, hb]

theorem coefficientRgReciprocalRectangle_dist_le {a b : ℝ} {c x : ℝ × ℝ}
    (hx : x ∈ coefficientRgReciprocalRectangle a b c) :
    dist x c ≤ max a b / 2 := by
  rcases hx with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨(abs_le.mpr ⟨by linarith, by linarith⟩).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)),
    (abs_le.mpr ⟨by linarith, by linarith⟩).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))⟩

private theorem volume_reciprocalInterval_inter_eq_zero {a u v : ℝ}
    (h : a ≤ |u - v|) :
    volume (Icc (u - a / 2) (u + a / 2) ∩ Icc (v - a / 2) (v + a / 2)) = 0 := by
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv)] at h
    refine measure_mono_null (t := {u + a / 2}) ?_ (by simp)
    rintro x ⟨⟨_, hx⟩, ⟨hx', _⟩⟩
    rw [mem_singleton_iff]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)] at h
    refine measure_mono_null (t := {v + a / 2}) ?_ (by simp)
    rintro x ⟨⟨hx', _⟩, ⟨_, hx⟩⟩
    rw [mem_singleton_iff]
    linarith

/-- Two different lifted modes in a shifted rectangular grid are separated
by one full step in at least one coordinate, so their closed cells overlap
only on null faces. This separation is independent of the twist shift. -/
theorem coefficientRgReciprocalRectangle_aedisjoint {a b : ℝ} {c d : ℝ × ℝ}
    (h : a ≤ |c.1 - d.1| ∨ b ≤ |c.2 - d.2|) :
    AEDisjoint volume (coefficientRgReciprocalRectangle a b c)
      (coefficientRgReciprocalRectangle a b d) := by
  change volume (coefficientRgReciprocalRectangle a b c ∩
    coefficientRgReciprocalRectangle a b d) = 0
  rw [coefficientRgReciprocalRectangle, coefficientRgReciprocalRectangle,
    prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod]
  rcases h with h | h
  · rw [volume_reciprocalInterval_inter_eq_zero h, zero_mul]
  · rw [volume_reciprocalInterval_inter_eq_zero h, mul_zero]

/-- The mesh-to-area constant is controlled by the diagonal aspect ratio.
It is independent of the overall torus size and of the shift. -/
theorem coefficientRgReciprocalRectangle_mesh_ratio {a b K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a / b ≤ K) (hba : b / a ≤ K) :
    (max a b / 2) ^ 2 / (a * b) ≤ K / 4 := by
  rcases le_total a b with hab' | hba'
  · rw [max_eq_right hab']
    calc
      _ = (b / a) / 4 := by field_simp; ring
      _ ≤ _ := by linarith
  · rw [max_eq_left hba']
    calc
      _ = (a / b) / 4 := by field_simp; ring
      _ ≤ _ := by linarith

/-- The centered cells for the actual character grid are almost everywhere
disjoint in the diagonal chart. The Fermi origin can be shifted
arbitrarily. Distinct characters must differ by at least one reciprocal
step in one coordinate (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgReciprocalRectangle_pairwise_of_axis_periods
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (origin : ℝ × ℝ)
    {m n : ℤ} (hm : 0 < m) (hn : 0 < n) (h₁ : (m, 0) ∈ Γ) (h₂ : (0, n) ∈ Γ) :
    Pairwise (AEDisjoint volume on fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
      coefficientRgReciprocalRectangle (2 * Real.pi / m) (2 * Real.pi / n)
        (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ) - origin)) := by
  intro χ ψ hne
  let p (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
    infraredCharacterMomentum (infraredShiftedCharacter Γ τ η)
  obtain ⟨k, hk⟩ := infraredTorus_character_resonance Γ τ hτ χ ψ ⟨(m, 0), h₁⟩
  obtain ⟨l, hl⟩ := infraredTorus_character_resonance Γ τ hτ χ ψ ⟨(0, n), h₂⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (p χ).1 - (p ψ).1 = (2 * Real.pi / m) * k := by
    rw [show (2 * Real.pi / m) * (k : ℝ) = (2 * Real.pi * k) / m by ring,
      eq_div_iff hm'.ne']
    simp [momentumPairing, p] at hk ⊢
    linarith
  have hl' : (p χ).2 - (p ψ).2 = (2 * Real.pi / n) * l := by
    rw [show (2 * Real.pi / n) * (l : ℝ) = (2 * Real.pi * l) / n by ring,
      eq_div_iff hn'.ne']
    simp [momentumPairing, p] at hl ⊢
    linarith
  have hlabels : k ≠ 0 ∨ l ≠ 0 := by
    by_contra! h
    apply hne (infraredShiftedCharacter_momentum_injective Γ τ hτ ?_)
    apply Prod.ext
    · exact sub_eq_zero.mp (by simpa [h.1] using hk')
    · exact sub_eq_zero.mp (by simpa [h.2] using hl')
  apply coefficientRgReciprocalRectangle_aedisjoint
  change 2 * Real.pi / m ≤ |(p χ - origin).1 - (p ψ - origin).1| ∨
    2 * Real.pi / n ≤ |(p χ - origin).2 - (p ψ - origin).2|
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
  rcases hlabels with hk0 | hl0
  · left
    rw [hk', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (m : ℝ))]
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.add_one_le_iff.mpr (abs_pos.mpr hk0))
    exact le_mul_of_one_le_right (by positivity) hkabs
  · right
    rw [hl', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / (n : ℝ))]
    have hlabs : (1 : ℝ) ≤ |(l : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |l| from Int.add_one_le_iff.mpr (abs_pos.mpr hl0))
    exact le_mul_of_one_le_right (by positivity) hlabs

end TiltedIsing.Impl.RG
