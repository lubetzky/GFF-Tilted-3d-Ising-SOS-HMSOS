-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthLineMajorant
public import TiltedIsing.Impl.RG.ReferencePlanarWidthMeasure
public import TiltedIsing.Impl.RG.ReferencePlanarSelectionTails
import Mathlib.Tactic

/-! # Integrable majorant at a fixed Gaussian width -/

public section
open MeasureTheory
open scoped ENNReal Pointwise
namespace TiltedIsing.Impl.RG

/-- Scalar dilation preserves finiteness of the integral of a measurable profile. -/
theorem referencePlanar_lintegral_inv_smul_ne_top (w : ℝ) (hw : 0 < w)
    (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) (hfin : ∫⁻ x, g x ≠ ∞) :
    ∫⁻ x, g (w⁻¹ • x) ≠ ∞ := by
  have hmap : Measure.map (fun x : ℝ × ℝ => w⁻¹ • x) volume =
      ENNReal.ofReal (w ^ 2) • volume := by
    ext S hS
    rw [Measure.map_apply (measurable_const_smul _) hS, Measure.smul_apply, smul_eq_mul]
    have hs : (fun x : ℝ × ℝ => w⁻¹ • x) ⁻¹' S = w • S := by
      ext x
      rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hw.ne']
    rw [hs, Measure.addHaar_smul]
    congr 2
    simp
  have hm := lintegral_map hg (measurable_const_smul w⁻¹) (μ := volume)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hm
  rw [← hm]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin

/-- A single even, bounded, integrable profile controls both kinds of lines at
fixed positive width, uniformly for sufficiently large torus sides. -/
theorem referencePlanar_widthLineMajorant (w : ℝ) (hw : 0 < w)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M) :
    ∃ G : ℝ × ℝ → ℝ≥0∞, Measurable G ∧ ∫⁻ y, G y ≠ ∞ ∧
      (∀ y, G (-y) = G y) ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ 1 ≤ B ∧
      (∀ y, G y ≤ B) ∧ ∀ L : ℝ, max 1 w ≤ L → ∀ hL : 0 < L,
        (∀ ω d, ‖d‖ ≤ L / 2 → ‖referenceUV_spatialBand L hL M h n ω d‖ₑ ≤ G d) ∧
        (∀ d, ‖d‖ ≤ L / 2 → ‖referencePlanar_widthPeriodicLift w L d‖ₑ ≤ G d) := by
  obtain ⟨g, hg, hgi, hge, B, hB, hB1, hgb, hlines⟩ :=
    referencePlanar_lineMajorant M h n hM
  let c : ℝ≥0∞ := ENNReal.ofReal ((w ^ 2)⁻¹)
  let G : ℝ × ℝ → ℝ≥0∞ := fun x => g x + c * g (w⁻¹ • x)
  have hc : c ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨G, hg.add (measurable_const.mul (hg.comp (measurable_const_smul _))), ?_, ?_,
    B + c * B, ENNReal.add_ne_top.mpr ⟨hB, ENNReal.mul_ne_top hc hB⟩, ?_, ?_, ?_⟩
  · rw [show G = fun x => g x + c * g (w⁻¹ • x) from rfl,
      lintegral_add_left hg, lintegral_const_mul' _ _ hc]
    exact ENNReal.add_ne_top.mpr ⟨hgi, ENNReal.mul_ne_top hc
      (referencePlanar_lintegral_inv_smul_ne_top w hw g hg hgi)⟩
  · intro y
    simp only [G, smul_neg, hge]
  · exact hB1.trans (le_add_right le_rfl)
  · intro y
    exact add_le_add (hgb y) (mul_le_mul' le_rfl (hgb _))
  · intro L hL hLpos
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hwL : w ≤ L := (le_max_right _ _).trans hL
    have hLw : 1 ≤ L / w := (le_div_iff₀ hw).2 (by simpa using hwL)
    constructor
    · intro ω d hd
      exact ((hlines L hL1 hLpos).1 ω d hd).trans (le_add_right le_rfl)
    · intro d hd
      have hp := referencePlanar_widthPotentialLine_le w L hw hwL d hd g
        ((hlines (L / w) hLw (div_pos hLpos hw)).2)
      exact hp.trans (le_add_left le_rfl)

/-- The fixed-width line is continuous when the scaled torus side is at least one. -/
theorem referencePlanar_widthPotentialLine_continuous (w L : ℝ) (hw : 0 < w)
    (hL : w ≤ L) : Continuous (referencePlanar_widthPeriodicLift w L) := by
  have hside : 1 ≤ L / w := (one_le_div hw).2 hL
  exact continuous_const.mul ((referencePlanar_torusPotentialLine_continuous (L / w) hside).comp
    (continuous_const_smul _))

/-- Periodicity of the width-dependent potential line on the original torus. -/
theorem referencePlanar_widthPotentialLine_add_shift (w L : ℝ) (hw : 0 < w)
    (d : ℝ × ℝ) (z : ℤ × ℤ) :
    referencePlanar_widthPeriodicLift w L (d + referencePlanar_shift L z) =
      referencePlanar_widthPeriodicLift w L d := by
  have hs : w⁻¹ • referencePlanar_shift L z = referencePlanar_shift (L / w) z := by
    ext <;> simp [referencePlanar_shift, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  simp only [referencePlanar_widthPeriodicLift, smul_add, hs,
    referencePlanar_toSquareTorus_add_shift]

end TiltedIsing.Impl.RG
