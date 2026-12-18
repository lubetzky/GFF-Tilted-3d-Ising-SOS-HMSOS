-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows
import all TiltedIsing.Impl.RG.WardTerminalProfilePoisson
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # The period-uniform product test with one integrated source -/

public section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open Packet7R1 GMT20Parameters WardMerger

private theorem markedProfileFourier_compact {m : ℕ} {r : ℝ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} (hJ : Packet9FourierSupportedIn r J)
    (i : Fin m) (χ : Bool) : HasCompactSupport (packet8ProfileFourier (J i χ)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) r)
  intro k hk
  have h := lt_of_not_ge (fun h => hk (hJ i χ k h))
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_iff.mpr ⟨by simpa [Real.norm_eq_abs] using (abs_fst_le_planeNorm k).trans h.le,
    by simpa [Real.norm_eq_abs] using (abs_snd_le_planeNorm k).trans h.le⟩

private theorem markedPeriodTest_bound_fixedChirality
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (χ : Fin m → Bool) {r : ℝ}
    (hJ : Packet9FourierSupportedIn r J) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, Measurable (packet9MarkedPeriodTest D anchor J χ L) ∧
      ∀ x, ‖packet9MarkedPeriodTest D anchor J χ L x‖ ≤ C := by
  classical
  choose B P hBP using fun i => supportedProfileNorms D (J i (χ i))
    (markedProfileFourier_compact hJ i (χ i))
  let I := Finset.univ.erase anchor
  let C := ENNReal.ofReal (B anchor) * ∏ i ∈ I, ENNReal.ofReal (P i)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (WithTop.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hT := ((tendsto_const_mul_atTop_of_pos hs).mpr tendsto_id).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT] with L hL hSide
  let T := s * L
  letI : Fact (0 < T) := ⟨mul_pos hs hL⟩
  choose S hS hL1 hSup using fun i => hBP i L hL hSide
  let Fourier (i : Fin m) := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i)))
  let K (i : Fin m) := packet7C3WardSpatialProfile T (S i) (Fourier i)
  have hK (i : Fin m) : Continuous (K i) := packet7C3WardSpatialProfile_continuous _ _ _
  let shift (x : Pos 0 m) (i : Fin m) :=
    referenceUV_toSquareTorus T (x (.inr i) - x (.inr anchor))
  let f (x : Pos 0 m) (z : ReferenceUVSquareTorus T) := ∏ i, K i (z + shift x i)
  have hEq (x : Pos 0 m) : packet9MarkedPeriodTest D anchor J χ L x = ∫ z, f x z := by
    rw [packet9MarkedPeriodTest, dif_pos hL]
    apply integral_congr_ae
    filter_upwards with z
    apply Finset.prod_congr rfl
    intro i _
    exact tsum_eq_sum fun q hq => by
      rw [show packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i))) q = 0
        from hS i q hq, zero_mul]
  have hTo : Continuous (referenceUV_toSquareTorus T) :=
    ((AddCircle.continuous_mk' T).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' T).comp continuous_snd)
  have hShift (i : Fin m) : Continuous (fun x => shift x i) :=
    hTo.comp ((continuous_apply _).sub (continuous_apply _))
  have hf : Continuous (Function.uncurry f) := by
    exact continuous_finsetProd _ fun i _ =>
      (hK i).comp (continuous_snd.add ((hShift i).comp continuous_fst))
  refine ⟨by rw [funext hEq]; exact hf.stronglyMeasurable.integral_prod_right'.measurable, ?_⟩
  intro x
  have hAnchor : shift x anchor = 0 := by
    simp [shift, referenceUV_toSquareTorus]
  have hb (z : ReferenceUVSquareTorus T) : ‖f x z‖ₑ ≤ ‖K anchor z‖ₑ *
      ∏ i ∈ I, ENNReal.ofReal (P i) := by
    change ‖∏ i, K i (z + shift x i)‖ₑ ≤ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ anchor), enorm_mul, hAnchor, add_zero]
    simp only [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    refine mul_le_mul' le_rfl (Finset.prod_le_prod' fun i _ => ?_)
    rw [ofReal_norm]
    exact hSup i _
  rw [hEq]
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ofReal_norm, ENNReal.ofReal_toReal hC]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono hb).trans ?_)
  rw [lintegral_mul_const _ (hK anchor).measurable.enorm]
  exact mul_le_mul' (hL1 anchor) le_rfl

/-- The restored product tests are measurable and uniformly bounded in their positions and
chirality labels for all large periods. One insertion pays its integrated (L^1) norm and
the remaining insertions pay their sup norms. -/
theorem packet9MarkedPeriodTest_eventually_bounded_measurable
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ}
    (hJ : Packet9FourierSupportedIn r J) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ χ, Measurable (packet9MarkedPeriodTest D anchor J χ L) ∧
      ∀ x, ‖packet9MarkedPeriodTest D anchor J χ L x‖ ≤ C := by
  classical
  choose C hC hTest using fun χ => markedPeriodTest_bound_fixedChirality D anchor J χ hJ
  refine ⟨∑ χ, C χ, Finset.sum_nonneg fun χ _ => hC χ, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hTest] with L hL χ
  exact ⟨(hL χ).1, fun x => ((hL χ).2 x).trans
    (Finset.single_le_sum (fun χ _ => hC χ) (Finset.mem_univ χ))⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
