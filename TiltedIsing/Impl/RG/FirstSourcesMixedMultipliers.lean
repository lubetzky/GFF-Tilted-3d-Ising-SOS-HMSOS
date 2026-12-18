-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesCanonicalConvergence
public import TiltedIsing.Impl.RG.FirstTreesSourceConvergence
import Mathlib.Tactic

/-! # Normalize the actual mixed sources against a summable majorant

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The positive majorant is evaluated before any signed
resummation. Ratios below divide only the explicit nonzero exponential
factors, never a possibly cancelling summed Gaussian coefficient.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers Grassmann

/-- The majorant interaction source is a nonzero positive exponential. -/
theorem firstSource_constantMultiplier (P : RGPlanarPattern) (R : ℝ) :
    rgPlanarPatternSourceMultiplier P (fun _ => (R : ℂ)) =
      (Real.exp (R*(rgPlanarPatternSize P : ℝ)) : ℂ) := by
  simp only [rgPlanarPatternSourceMultiplier,Finset.prod_const,← Complex.exp_nat_mul,
    rgPlanarPatternEdges_card,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_exp]
  congr 1
  ring

/-- Each actual interaction factor is dominated by its positive-source
majorant, without resumming input patterns. -/
theorem firstSource_patternMultiplier_norm_le (P : RGPlanarPattern)
    (A : (HexVertex × HexVertex) → ℂ) (R : ℝ) (hA : ∀ e, ‖A e‖ ≤ R) :
    ‖rgPlanarPatternSourceMultiplier P A‖ ≤ Real.exp (R*(rgPlanarPatternSize P : ℝ)) := by
  unfold rgPlanarPatternSourceMultiplier
  rw [norm_prod]
  calc
    _ ≤ ∏ e ∈ rgPlanarPatternEdges P, Real.exp R := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro e he
      exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hA e))
    _ = _ := by
      rw [Finset.prod_const,← Real.exp_nat_mul,rgPlanarPatternEdges_card]
      congr 1
      ring

/-- The exponential with its constant removed has the sharp positive
Taylor majorant. This retains the O(R) gain at pure source vertices. -/
theorem firstSource_norm_exp_sub_one_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp z - 1‖ ≤ Real.exp R - 1 := by
  have hh := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z 1
  simp only [Finset.range_one,Finset.sum_singleton,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one] at hh
  exact hh.trans (sub_le_sub_right (Real.exp_le_exp.mpr hz) 1)

/-- Explicit normalized vertex factors on the mixed physical carrier. -/
noncomputable def firstSourceMixedMultiplier (R : ℝ)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ) :
    FirstSourceCombinedInput → ℂ
  | .inl p => rgPlanarPatternSourceMultiplier p.1 A /
      (Real.exp (R*(rgPlanarPatternSize p.1 : ℝ)) : ℂ)
  | .inr e => (Complex.exp (Afree e)-1)/(Real.exp R-1 : ℝ)

theorem firstSourceMixedMultiplier_norm_le (R : ℝ) (hR : 0 < R)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (J : Finset FirstSourceEdge) (hA : ∀ e, ‖A e‖ ≤ R)
    (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ R) (p : FirstSourceFiniteInput J) :
    ‖firstSourceMixedMultiplier R A Afree (firstSourceFiniteInputMap J p)‖ ≤ 1 := by
  cases p with
  | inl p =>
      change ‖rgPlanarPatternSourceMultiplier p.1 A / (Real.exp (R*_) : ℂ)‖ ≤ 1
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (div_le_one (Real.exp_pos _)).mpr (firstSource_patternMultiplier_norm_le p.1 A R hA)
  | inr e =>
      have he : 0 < Real.exp R-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hR)
      change ‖(Complex.exp (Afree e.val)-1)/((Real.exp R-1 : ℝ) : ℂ)‖ ≤ 1
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
      exact (div_le_one he).mpr (firstSource_norm_exp_sub_one_le (hfree e.val e.property))

/-- Multiplying the majorant input by the normalized factor gives the
original source coefficient, including the actual edge weight and twist.
No nonvanishing premise on the physical coefficient is needed. -/
theorem firstSourceMixedMultiplier_mul_coefficient
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (twist : Fin 3 → ℂ) (R : ℝ) (hR : 0 < R)
    (J : Finset FirstSourceEdge) (A : (HexVertex × HexVertex) → ℂ)
    (Afree : FirstSourceEdge → ℂ) (p : FirstSourceCombinedInput) :
    firstSourceMixedMultiplier R A Afree p *
      firstSourceCombinedCoefficient Q w twist (fun _ => (R : ℂ)) J (fun _ => (R : ℂ)) p =
        firstSourceCombinedCoefficient Q w twist A J Afree p := by
  have he : (Real.exp R-1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hR))
  cases p with
  | inl p =>
      simp only [firstSourceMixedMultiplier,firstSourceCombinedCoefficient,firstSource_constantMultiplier]
      rw [← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  | inr e =>
      simp only [firstSourceMixedMultiplier,firstSourceCombinedCoefficient]
      split_ifs
      · simp only [firstSourceFreeCoefficient,← Complex.ofReal_exp,← Complex.ofReal_one,
          ← Complex.ofReal_sub]
        have hec : Complex.exp (R : ℂ)-1 ≠ 0 := by
          rw [← Complex.ofReal_exp,← Complex.ofReal_one,← Complex.ofReal_sub]
          exact Complex.ofReal_ne_zero.mpr he
        push_cast
        field_simp [hec]
      · simp

/-- Vertex multipliers pass through the actual source cumulant by
multilinearity of the normalized Berezin functional. -/
theorem firstSourceCombinedCumulant_mul_coefficient
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (z coefficient : Fin (r+1) → ℂ) :
    firstSourceCombinedCumulant L T D ζ radius c site p (fun v => z v * coefficient v) =
      (∏ v, z v) • firstSourceCombinedCumulant L T D ζ radius c site p coefficient := by
  unfold firstSourceCombinedCumulant
  simp only [mul_smul]
  exact firstTreeCovarianceCumulant_smul_inputs _ _ _

/-- Exact normalized multiplier formula for the physical window
coefficient. The same support restriction and logarithmic factorial
occur on both sides. -/
theorem firstSourceMixedWindow_eq_activity
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (hR : 0 < R) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    firstSourceCombinedWindowCoefficient L T D ζ radius c site (firstSourceFiniteInputMap J)
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window i U =
    (∏ v, firstSourceMixedMultiplier R A Afree (firstSourceFiniteInputMap J (i.2 v))) *
      firstSourceCombinedWindowCoefficient L T D ζ radius c site (firstSourceFiniteInputMap J)
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
          (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U := by
  unfold firstSourceCombinedWindowCoefficient
  split_ifs
  · unfold firstSourceCombinedLogCoefficient
    have he : (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) ∘ i.2 =
        fun v => firstSourceMixedMultiplier R A Afree (firstSourceFiniteInputMap J (i.2 v)) *
          firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J (fun _ => (R : ℂ))
            (firstSourceFiniteInputMap J (i.2 v)) := by
      funext v
      exact (firstSourceMixedMultiplier_mul_coefficient Q D.weights twist R hR J A Afree _).symm
    rw [he,firstSourceCombinedCumulant_mul_coefficient,map_smul,smul_eq_mul,mul_div_assoc]
    rfl
  · simp

end TiltedIsing.Impl.RG
