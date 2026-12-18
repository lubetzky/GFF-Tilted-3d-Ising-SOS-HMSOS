-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeMultiplier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import TiltedIsing.Impl.RG.DressedDispersionSourcePeriodization
import Mathlib.Tactic

/-! # The absorbed correction in relative neighbourhoods of the zeros -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

/-- The UV or first-shell correction before contraction. Its numerator
is the outer to native cutoff difference. The denominator includes the
exact quadratic absorption, in the local relative momentum. -/
@[expose] noncomputable def physicalTorusUVLocalCorrection
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (j w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  let b := ((adaptedInfraredCutoff O 0 q -
    nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) q : ℝ) : ℂ)
  let a := if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q
  b / (localDispersion O.shell w q + b * a)

private theorem divide_absorbedFactor_eq {D b a : ℂ} (h : D = 0 → b = 0) :
    (b / D) / (1 + (b / D) * a) = b / (D + b * a) := by
  by_cases hd : D = 0
  · simp [h hd]
  have he : 1 + (b / D) * a = (D + b * a) / D := by
    rw [add_div, div_self hd]
    ring
  rw [he, div_div_div_cancel_right₀ hd]

/-- The effective multiplier is the original moving fast symbol plus
two translates of the local correction. Periodizing the relative
correction uses the same half-open chart as the actual grid. -/
theorem physicalTorusUVNativeFast_eq_add_localCorrections
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (j : Fin 2) (k : ℝ × ℝ) :
    let P := sourceFastSetup F z
    physicalTorusUVNativeFastSymbol P O j k =
      movingFastCovarianceSymbol P k + ∑ w : Fin 2, physicalTorusUVLocalCorrection P O j w
        (physicalTorusChartDifference k (O.shell.p w)) := by
  intro P
  let q (w : Fin 2) := physicalTorusChartDifference k (O.shell.p w)
  let χ (w : Fin 2) := adaptedInfraredCutoff O 0 (q w)
  let ν (w : Fin 2) := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) (q w)
  let g (w : Fin 2) := physicalTorusUVLocalCorrection P O j w (q w)
  let a := witnessMovingCompensatingJet P k
  have hp : O.shell.p = physicalDispersionPointCoordinates P := hO.2.1
  have hχ := physicalTorusUVOuterCutoff_eq_of_physicalChart F z O hO
  have hq (w : Fin 2) :
      q w = physicalTorusChartDifference k (physicalDispersionPointCoordinates P w) := by
    dsimp only [q]
    rw [hp]
  have hactive :
      physicalDispersionCutoff P k = χ 0 + χ 1 := by
    dsimp only [χ]
    rw [hχ, hq 0, hq 1]
    rfl
  have hdisj : χ 0 = 0 ∨ χ 1 = 0 := by
    dsimp only [χ]
    rw [hχ, hq 0, hq 1]
    exact witnessMovingCutoff_chartDisjoint F z k
  have hν (w : Fin 2) (h : χ w = 0) : ν w = 0 := by
    by_contra hn
    exact zero_ne_one (h.symm.trans (movingNativeChart_outer_plateau O _ (q w) hn))
  have hg (w : Fin 2) (h : χ w = 0) : g w = 0 := by
    change ((χ w - ν w : ℝ) : ℂ) / _ = 0
    simp only [h, hν w h, sub_self, Complex.ofReal_zero, zero_div]
  have he (w : Fin 2) (hw : χ w ≠ 0) :
      (1 - (ν w : ℂ)) / (P.mu k - (ν w : ℂ) * a) =
        movingFastCovarianceSymbol P k + g w := by
    have hcut : physicalDispersionCutoff P k = χ w := by
      rw [hactive]
      by_cases h : w = 0
      · subst w
        rw [hdisj.resolve_left hw, add_zero]
      · have h' := Fin.eq_one_of_ne_zero w h
        subst w
        rw [hdisj.resolve_right hw, zero_add]
    have ha : a =
        if w = 0 then physicalDispersionJetPlus P (q w) else physicalDispersionJetMinus P (q w) := by
      unfold a witnessMovingCompensatingJet
      rw [← hq 0, ← hq 1, ← hχ]
      by_cases h : w = 0
      · subst w
        rw [ite_eq_right hw, ite_eq_left rfl]
      · have h' := Fin.eq_one_of_ne_zero w h
        subst w
        rw [ite_eq_left (hdisj.resolve_right hw), ite_eq_right one_ne_zero]
    have hD : localDispersion O.shell w (q w) = P.mu k - (χ w : ℂ) * a := by
      have hphys : physicalDressedDispersion P k = localDispersion O.shell w (q w) := by
        obtain ⟨l,n,h⟩ := physicalTorusChartDifference_reconstruct_shell k (O.shell.p w)
        unfold localDispersion
        rw [hO.2.2.1]
        conv_lhs => rw [h, physicalDressedDispersion_periodic]
      have hf := witnessMovingCompensatingJet_factorization F z k
      change P.mu k - physicalDressedDispersion P k = (physicalDispersionCutoff P k : ℂ) * a at hf
      rw [hphys, hcut] at hf
      linear_combination -hf
    have hgeom : P.mu k - (χ w : ℂ) * a = 0 → χ w = ν w := by
      rw [← hD]
      exact physicalTorusUVCutoffs_eq_of_localZero O j w (q w)
    have hcorr : g w = ((χ w : ℂ) - (ν w : ℂ)) /
        (P.mu k - (χ w : ℂ) * a + ((χ w : ℂ) - (ν w : ℂ)) * a) := by
      unfold g physicalTorusUVLocalCorrection
      dsimp only
      rw [← ha, hD]
      simp only [χ, ν, Complex.ofReal_sub]
    have hfast : movingFastCovarianceSymbol P k = (1 - (χ w : ℂ)) / P.mu k := by
      by_cases hzero : P.mu k = 0
      · simp [movingFastCovarianceSymbol, hzero]
      · rw [movingFastCovariance_sourceFormula P k hzero, hcut]
    rw [hfast, hcorr, ← divide_absorbedFactor_eq (fun h => by rw [hgeom h, sub_self])]
    symm
    apply physicalTorusFast_add_absorbedCutoff_of_plateau
    · intro hn
      exact_mod_cast movingNativeChart_outer_plateau O _ (q w) (by exact_mod_cast hn : ν w ≠ 0)
    · intro hd
      exact_mod_cast hgeom hd
  change physicalTorusUVNativeFastSymbol P O j k = _ + ∑ w, g w
  rw [physicalTorusUVNativeFastSymbol, show physicalTorusUVNativeLowPass O j k = ν 0 + ν 1 from
    Fin.sum_univ_two ν, Fin.sum_univ_two]
  by_cases h₀ : χ 0 = 0
  · by_cases h₁ : χ 1 = 0
    · rw [hg 0 h₀, hg 1 h₁, hν 0 h₀, hν 1 h₁, add_zero, add_zero]
      have hcut : physicalDispersionCutoff P k = 0 := by rw [hactive, h₀, h₁, add_zero]
      by_cases hzero : P.mu k = 0
      · simp [movingFastCovarianceSymbol, hzero]
      · rw [movingFastCovariance_sourceFormula P k hzero, hcut]
        simp
    · rw [hg 0 h₀, hν 0 h₀, zero_add, zero_add]
      exact he 1 h₁
  · have h₁ := hdisj.resolve_left h₀
    rw [hg 1 h₁, hν 1 h₁, add_zero, add_zero]
    exact he 0 h₀

end TiltedIsing.Impl.RG.Packet3

