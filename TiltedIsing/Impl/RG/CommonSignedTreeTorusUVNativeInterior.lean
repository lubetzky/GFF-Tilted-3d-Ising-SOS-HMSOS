-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeMultiplier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVJetReserve
import Mathlib.Tactic

/-! # The interior stencil for the absorbed covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ContDiff

/-- The compensated native fast symbol preserves the unit bound on a
complete bare Kasteleyn stencil. This controls the interior slots of
the fat patch Gram estimate. §5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]. -/
theorem physicalTorusUVNativeFast_interior_le_of_chartBounds
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (k : ℝ × ℝ) :
    let P := sourceFastSetup F z
    ‖P.mu k * physicalTorusUVNativeFastSymbol P O j k‖ ≤ 1 := by
  intro P
  let s := O.shell.dStar.val
  let q (w : Fin 2) := physicalTorusChartDifference k (O.shell.p w)
  let χ (w : Fin 2) := adaptedInfraredCutoff O 0 (q w)
  let ν (w : Fin 2) := nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) (q w)
  let a := witnessMovingCompensatingJet P k
  have hp : O.shell.p = physicalDispersionPointCoordinates P := hO.2.1
  have hχ := physicalTorusUVOuterCutoff_eq_of_physicalChart F z O hO
  have hcut (w : Fin 2) :
      χ w = physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k (physicalDispersionPointCoordinates P w)) := by
    change adaptedInfraredCutoff O 0 (q w) = _
    rw [hχ]
    change physicalDispersionAdaptedCutoff P (q w) = _
    dsimp only [q]
    rw [hp]
  have hdisj : χ 0 = 0 ∨ χ 1 = 0 := by
    rw [hcut, hcut]
    exact witnessMovingCutoff_chartDisjoint F z k
  have hν₀ (w : Fin 2) (h : χ w = 0) : ν w = 0 := by
    by_contra hne
    exact zero_ne_one (h.symm.trans (movingNativeChart_outer_plateau O _ (q w) hne))
  have hνrange (w : Fin 2) : 0 ≤ ν w ∧ ν w ≤ 1 := nativeCutoff_bounds _ _ _
  have hνtotal : physicalTorusUVNativeLowPass O j k = ν 0 + ν 1 := Fin.sum_univ_two ν
  have hrange : 0 ≤ physicalTorusUVNativeLowPass O j k ∧ physicalTorusUVNativeLowPass O j k ≤ 1 := by
    rw [hνtotal]
    rcases hdisj with h | h
    · rw [hν₀ _ h, zero_add]
      exact hνrange 1
    · rw [hν₀ _ h, add_zero]
      exact hνrange 0
  unfold physicalTorusUVNativeFastSymbol
  dsimp only
  apply physicalTorusUVNativeFast_interior_le_of_jetBound _ _ _ hrange
  intro hpos hlt
  rw [hνtotal] at hpos hlt
  have htransition : ∃ w : Fin 2, 0 < ν w ∧ ν w < 1 := by
    rcases hdisj with h | h
    · rw [hν₀ _ h, zero_add] at hpos hlt
      exact ⟨1, hpos, hlt⟩
    · rw [hν₀ _ h, add_zero] at hpos hlt
      exact ⟨0, hpos, hlt⟩
  obtain ⟨w, hw₁, hw₂⟩ := htransition
  have hχ₁ : χ w = 1 := movingNativeChart_outer_plateau O _ (q w) hw₁.ne'
  have he : χ w ≠ ν w := hχ₁.trans_ne (ne_of_gt hw₂)
  obtain ⟨hlo,hhi⟩ := cutoffDifference_window O j he
  have hq : ‖q w‖ ≤ 2 * I * s := calc
    ‖q w‖ = ‖O.A.symm (O.A (q w))‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A (q w)‖ :=
      O.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ I * (2 * s) :=
      mul_le_mul hmap ((momentumProductNorm_le _).trans hhi) (norm_nonneg _) hI.le
    _ = _ := by ring
  have hs : 0 < s := O.shell.dStar.property
  have herr : E * ‖q w‖ ^ 2 ≤ s/8 := calc
    _ ≤ E * (2*I*s)^2 := by gcongr
    _ = (E * (2*I)^2 * s) * s := by ring
    _ ≤ (1/8) * s := mul_le_mul_of_nonneg_right hcapD hs.le
    _ = _ := by ring
  let D := localDispersion O.shell w (q w)
  have hD : s / 8 ≤ ‖D‖ := by
    have ht := infrared_quadratic_taylor_bound O.shell.D_gevreyTwo.1 E hE hderiv (O.shell.p w) (q w)
    rw [O.shell.zero, sub_zero, (O.shell.hasDifferential _).fderiv] at ht
    change ‖D - linearDispersion O.shell w (q w)‖ ≤ _ at ht
    have h := norm_sub_le D (D - linearDispersion O.shell w (q w))
    rw [sub_sub_cancel, adaptedLinearDispersion_norm] at h
    linarith [ht.trans herr]
  have ha : a = if w = 0 then physicalDispersionJetPlus P (q w) else physicalDispersionJetMinus P (q w) := by
    have hqeq (u : Fin 2) : q u = physicalTorusChartDifference k (physicalDispersionPointCoordinates P u) := by
      dsimp only [q]
      rw [hp]
    unfold a witnessMovingCompensatingJet
    rw [← hqeq 0, ← hqeq 1, ← hχ]
    change (if χ 0 = 0 then physicalDispersionJetMinus P (q 1)
      else physicalDispersionJetPlus P (q 0)) = _
    by_cases hw : w = 0
    · subst w
      rw [ite_eq_right (hχ₁.trans_ne one_ne_zero), ite_eq_left rfl]
    · have hw' : w = 1 := Fin.eq_one_of_ne_zero w hw
      subst w
      rw [ite_eq_left (hdisj.resolve_right (hχ₁.trans_ne one_ne_zero)), ite_eq_right one_ne_zero]
  have hP : P.s0.val = s := congrArg Subtype.val hO.1.symm
  have hparam : physicalChartParameterNorm P.y ≤ s := by
    have hs' : s = F.s₀.val := congrArg Subtype.val hO.1
    rw [hs']
    exact z.property.trans (mul_le_of_le_one_left F.s₀.property.le
      (F.bStar_small.trans (dressedSourceFastScale_spec F.source).2.2.2.2))
  have hJ : ‖a‖ ≤ s / 16 := calc
    _ ≤ (s + 2 * ‖q w‖) * s := by
      obtain ⟨hplus,hminus⟩ := compensatingJet_norm_le P (q w) s hparam
      rw [hP] at hplus hminus
      rw [ha]
      split <;> assumption
    _ ≤ (s + 2 * (2 * I * s)) * s := by gcongr
    _ = ((1+4*I)*s)*s := by ring
    _ ≤ (1/16)*s := mul_le_mul_of_nonneg_right hcapJ hs.le
    _ = _ := by ring
  have hglobal : physicalDressedDispersion P k = D := by
    obtain ⟨m,n,h⟩ := physicalTorusChartDifference_reconstruct_shell k (O.shell.p w)
    unfold D localDispersion
    rw [hO.2.2.1]
    conv_lhs => rw [h, physicalDressedDispersion_periodic]
  have hcutglobal : physicalDispersionCutoff P k = 1 := by
    change _ = 1
    have hh : physicalDispersionCutoff P k = χ 0 + χ 1 := by
      rw [hcut, hcut]
      rfl
    rw [hh]
    by_cases hw : w = 0
    · subst w
      rw [hχ₁, hdisj.resolve_left (hχ₁.trans_ne one_ne_zero), add_zero]
    · have hw' : w = 1 := Fin.eq_one_of_ne_zero w hw
      subst w
      rw [hχ₁, hdisj.resolve_right (hχ₁.trans_ne one_ne_zero), zero_add]
  have hf := witnessMovingCompensatingJet_factorization F z k
  change P.mu k - physicalDressedDispersion P k = (physicalDispersionCutoff P k : ℂ) * a at hf
  rw [hglobal, hcutglobal, Complex.ofReal_one, one_mul] at hf
  have h := norm_sub_le (P.mu k) a
  rw [show P.mu k - a = D by linear_combination hf] at h
  linarith

end TiltedIsing.Impl.RG.Packet3

