-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceOrdinaryCutoffControl
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import all TiltedIsing.Impl.Reference.GMT17ReferenceDictionary
import Mathlib.Tactic

/-! # Cutoff dependence of the absorbed S5 shell multiplier -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem o4AbsorptionDenominator_lower (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) : (1/2 : ℝ) ≤ ‖1 + z * (x : ℂ)‖ := by
  have hm : ‖z * (x : ℂ)‖ ≤ (1/2 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
    exact (mul_le_of_le_one_right (norm_nonneg z) hx₁).trans hz
  have h := norm_sub_le (1 + z * (x : ℂ)) (z * (x : ℂ))
  rw [add_sub_cancel_right, norm_one] at h
  linarith

private theorem o4AbsorptionFactor_sub_le (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (z w : ℂ) (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) :
    ‖(1+z)/(1+z*(x : ℂ)) - (1+w)/(1+w*(x : ℂ))‖ ≤ 4*‖z-w‖ := by
  have h₁ := o4AbsorptionDenominator_lower x hx hx₁ z hz
  have h₂ := o4AbsorptionDenominator_lower x hx hx₁ w hw
  have hn₁ : (1+z*(x : ℂ)) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h₁)
  have hn₂ : (1+w*(x : ℂ)) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h₂)
  have he :
      (1+z)/(1+z*(x : ℂ)) - (1+w)/(1+w*(x : ℂ)) =
        ((1-(x : ℂ))*(z-w))/((1+z*(x : ℂ))*(1+w*(x : ℂ))) := by
    rw [div_sub_div _ _ hn₁ hn₂]
    congr 1
    ring
  rw [he, norm_div, norm_mul, norm_mul]
  have hnum : ‖(1 : ℂ)-(x : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx₁)]
    linarith
  have hden : (1/4 : ℝ) ≤ ‖1+z*(x : ℂ)‖ * ‖1+w*(x : ℂ)‖ := by
    simpa only [show (1/2 : ℝ)*(1/2) = 1/4 by norm_num] using
      mul_le_mul h₁ h₂ (by norm_num) (norm_nonneg _)
  calc
    _ ≤ (1 * ‖z-w‖)/(1/4 : ℝ) :=
      div_le_div₀ (mul_nonneg zero_le_one (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hnum (norm_nonneg _)) (by norm_num) hden
    _ = _ := by ring

private theorem o4IRCutoff_add_uvIndex (D : AdaptedInfraredCutoffData)
    (N j : ℕ) (p : ℝ × ℝ) :
    (gmt20MatchingParameters D).irCutoff (o4UVRadius D N) (N+j) p =
      (gmt20MatchingParameters D).irCutoff (gmt20MatchingRadius D) j p := by
  unfold GMT20Parameters.irCutoff GMT20Parameters.irProfile o4UVRadius
  congr 1
  rw [pow_add]
  have hb : (2 : ℝ)^N ≠ 0 := by positivity
  field_simp

/-- The actual bare S5 shell shape is independent of the UV depth.
On the closed half-unit scalar disc the change in its absorbed
multiplier is bounded by the bare shell times four times the scalar
change. The estimate is uniform over modes, periods and charts. -/
theorem o4GaussianAbsorbedShell_cutoffDifference_le
    (D : AdaptedInfraredCutoffData) (N M j : ℕ) (p : ℝ × ℝ)
    (z w : ℂ) (hz : ‖z‖ ≤ 1/2) (hw : ‖w‖ ≤ 1/2) :
    let P := gmt20MatchingParameters D
    ‖P.absorbedShell (o4UVRadius D N) (N+j) z p -
      P.absorbedShell (o4UVRadius D M) (M+j) w p‖ ≤
        4 * ‖z-w‖ * |P.irShell (gmt20MatchingRadius D) j p| := by
  intro P
  let b := gmt20MatchingRadius D
  have hc (n k : ℕ) : P.irCutoff (o4UVRadius D n) (n+k) p = P.irCutoff b k p :=
    o4IRCutoff_add_uvIndex D n k p
  have hs (n : ℕ) : P.irShell (o4UVRadius D n) (n+j) p = P.irShell b j p := by
    unfold GMT20Parameters.irShell
    rw [hc, show n+j+1 = n+(j+1) by omega, hc]
  let x := P.irCutoff b j p
  have hx : 0 ≤ x := P.chi.nonneg _
  have hx₁ : x ≤ 1 := P.chi.le_one _
  have h := o4AbsorptionFactor_sub_le x hx hx₁ z w hz hw
  unfold GMT20Parameters.absorbedShell
  rw [hs, hs, hc, hc, mul_div_assoc, mul_div_assoc, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- The ordinary scalar cutoff limit controls the pointwise absorbed
shell symbol at fixed infrared scale, with a uniform multiplier
estimate before the mode is chosen. -/
theorem o4GaussianAbsorbedShell_cutoffTendsto_of_ordinaryCutoffControl
    {D : AdaptedInfraredCutoffData} {g : ℝ} (H : O4ReferenceOrdinaryCutoffControl D g)
    (j : ℕ) (hj : j ≠ 0) :
    let P := gmt20MatchingParameters D
    let z N := P.scalarRatio (o4GaussianJets D g N j)
    ∃ Z : ℂ, ‖Z‖ ≤ 1/2 ∧
      Tendsto z atTop (𝓝 Z) ∧
      ∀ p, Tendsto (fun N => P.absorbedShell (o4UVRadius D N) (N+j) (z N) p)
        atTop (𝓝 (P.absorbedShell (gmt20MatchingRadius D) j Z p)) := by
  intro P z
  obtain ⟨B,hB⟩ := H.cutoffJets j
  have hz : Tendsto z atTop (𝓝 B.2) := hB.snd_nhds
  have hs (N : ℕ) : ‖z N‖ ≤ 1/2 := (H.scalarReserve N j hj).le
  have hB' : ‖B.2‖ ≤ 1/2 := le_of_tendsto' hz.norm hs
  refine ⟨B.2,hB',hz,fun p => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h0 : Tendsto (fun N => 4*‖z N - B.2‖*|P.irShell (gmt20MatchingRadius D) j p|)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul] using
      (((hz.sub_const B.2).norm.const_mul 4).mul_const |P.irShell (gmt20MatchingRadius D) j p|)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h0
  simpa only [o4UVRadius, pow_zero, one_mul, Nat.zero_add] using
    (o4GaussianAbsorbedShell_cutoffDifference_le D N 0 j p (z N) B.2 (hs N) hB')

end TiltedIsing.Impl.RG
