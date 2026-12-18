-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.ModeWeight
import all TiltedIsing.Impl.Transfer.HmsosLeafSpectralTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.Denumerable
import Mathlib.Topology.Semicontinuity.Basic

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.V2

private theorem tendsto_modeWeight_cofinite {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i : (ℤ × ℤ) × Bool => modeWeight r i.1) cofinite (𝓝 0) := by
  let base (i : (ℤ × ℤ) × Bool) : ℝ := 1 + (i.1.1 : ℝ) ^ 2 + (i.1.2 : ℝ) ^ 2
  have hb : Tendsto base cofinite atTop := by
    refine tendsto_atTop.2 fun A => eventually_cofinite.2 ?_
    let B : ℤ := ⌈A⌉
    refine (((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).prod
      (Set.finite_univ (α := Bool))).subset ?_
    intro i hi
    change ¬ A ≤ base i at hi
    have hcoord (m : ℤ) (hm : (m : ℝ) ^ 2 ≤ base i - 1) : m ∈ Set.Icc (-B) B := by
      have hbound : |(m : ℝ)| ≤ 1 + (m : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (|(m : ℝ)| - 1 / 2), sq_abs (m : ℝ)]
      have hceil : |(m : ℝ)| ≤ (B : ℝ) :=
        hbound.trans ((by linarith : 1 + (m : ℝ) ^ 2 ≤ base i).trans
          ((lt_of_not_ge hi).le.trans (Int.le_ceil A)))
      obtain ⟨hl, hu⟩ := abs_le.mp hceil
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    exact ⟨⟨hcoord i.1.1 (by dsimp [base]; nlinarith [sq_nonneg (i.1.2 : ℝ)]),
      hcoord i.1.2 (by dsimp [base]; nlinarith [sq_nonneg (i.1.1 : ℝ)])⟩, Set.mem_univ _⟩
  simpa only [Function.comp_def, base, modeWeight, neg_div] using
    (tendsto_rpow_neg_atTop (show 0 < r / 2 by positivity)).comp hb

private noncomputable def reindexLp {ι κ : Type} (e : ι ≃ κ)
    (x : lp (fun _ : κ => ℝ) 2) : lp (fun _ : ι => ℝ) 2 :=
  ⟨fun i => x (e i), memℓp_gen (e.summable_iff.mpr
    ((lp.memℓp x).summable (by norm_num)))⟩

private theorem isometry_reindexLp {ι κ : Type} (e : ι ≃ κ) :
    Isometry (reindexLp e) := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [dist_eq_norm]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have he : ‖reindexLp e x - reindexLp e y‖ ^ (2 : ℝ≥0∞).toReal =
      ‖x - y‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    simp only [lp.coeFn_sub, Pi.sub_apply]
    change (∑' i, ‖x (e i) - y (e i)‖ ^ (2 : ℝ≥0∞).toReal) = _
    exact
      (e.tsum_eq fun i => ‖x i - y i‖ ^ (2 : ℝ≥0∞).toReal)
  exact (Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _)) he

/-- A bound on the weighted window energy defines a compact subset of the window space. -/
theorem isCompact_weightedBall {r : ℝ} (hr : 0 < r) (R : ℝ) :
    IsCompact {x : lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2 |
      ∑' i, ENNReal.ofReal ((x i / modeWeight r i.1) ^ 2) ≤ ENNReal.ofReal R} := by
  let ι := (ℤ × ℤ) × Bool
  let w (i : ι) := modeWeight r i.1
  have hw (i : ι) : 0 < w i := by dsimp [w, modeWeight]; positivity
  have hwle (i : ι) : ‖w i‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hw i).le]
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg (i.1.1 : ℝ), sq_nonneg (i.1.2 : ℝ)]) (by linarith)
  let e : (ℕ × ℕ) ≃ ι := Classical.choice inferInstance
  let A := {x : lp (fun _ : ι => ℝ) 2 |
    ∑' i, ENNReal.ofReal ((x i / w i) ^ 2) ≤ ENNReal.ofReal R}
  change IsCompact A
  have hclosed : IsClosed A := by
    change IsClosed ((fun x : lp (fun _ : ι => ℝ) 2 =>
      ∑' i, ENNReal.ofReal ((x i / w i) ^ 2)) ⁻¹' Set.Iic (ENNReal.ofReal R))
    apply LowerSemicontinuous.isClosed_preimage
    apply lowerSemicontinuous_tsum
    intro i
    exact (ENNReal.continuous_ofReal.comp
      (((lp.evalCLM ℝ (fun _ : ι => ℝ) 2 i).continuous.div_const (w i)).pow 2)).lowerSemicontinuous
  have hcompact := TiltedIsing.Impl.Height.isCompact_weightedLpBall (w ∘ e)
    (fun i => hwle (e i)) ((tendsto_modeWeight_cofinite hr).comp e.injective.tendsto_cofinite)
    (Real.sqrt (max R 0)) (Real.sqrt_nonneg _)
  apply (hcompact.image (isometry_reindexLp e.symm).continuous).of_isClosed_subset hclosed
  intro x hx
  have hfinite : (∑' i, ENNReal.ofReal ((x i / w i) ^ 2)) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have hs : Summable (fun i => (x i / w i) ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfinite
  have hv : Memℓp (fun i => x i / w i) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hs
  let v : lp (fun _ : ι => ℝ) 2 := ⟨_, hv⟩
  have hvR : ‖v‖ ≤ Real.sqrt (max R 0) := by
    apply lp.norm_le_of_tsum_le (by norm_num) (Real.sqrt_nonneg _)
    change (∑' i, ‖x i / w i‖ ^ (2 : ℝ≥0∞).toReal) ≤
      (Real.sqrt (max R 0)) ^ (2 : ℝ≥0∞).toReal
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (le_max_right R 0)]
    have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rwa [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs,
      ENNReal.toReal_ofReal (tsum_nonneg fun i => sq_nonneg _), ENNReal.toReal_ofReal'] at hbound
  refine ⟨reindexLp e x, subset_closure ?_, ?_⟩
  · refine ⟨reindexLp e v, ?_, fun i => ?_⟩
    · convert hvR using 1
      simpa only [dist_zero_right, show reindexLp e 0 = 0 from lp.ext (funext fun _ => rfl)] using
        (isometry_reindexLp e).dist_eq v 0
    · change x (e i) = w (e i) * (x (e i) / w (e i))
      rw [mul_div_cancel₀ _ (hw (e i)).ne']
  · exact lp.ext (funext fun i => congrArg (fun j => x j) (e.apply_symm_apply i))

end TiltedIsing.V2
