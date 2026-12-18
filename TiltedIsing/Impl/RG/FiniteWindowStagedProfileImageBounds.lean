-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTerminalProfilePeriodization
public import TiltedIsing.Impl.RG.AllOrderReferenceAdaptedSupport
import TiltedIsing.Impl.Reference.PlaneLineSpectrum
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.Height.HeightTestSummable
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Bounds for Schwartz images on square position tori -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 WardMerger

private theorem imageMajorant (F : 𝓢(ReferenceSamplingPlane, ℂ)) :
    ∃ u : (ℤ × ℤ) → ℝ, Summable u ∧ ∀ (T : ℝ), 1 ≤ T →
      ∀ x : ℝ × ℝ, ‖x‖ ≤ T / 2 → ∀ n : ℤ × ℤ,
        ‖F (referencePairCoordinates.symm (x + (T * (n.1 : ℝ), T * (n.2 : ℝ))))‖ ≤ u n := by
  let C := 2 ^ 4 * (Finset.Iic (4,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  let v (z : ℤ) : ℝ := 1 / (1 + |(z : ℝ)|)^2
  let u (z : ℤ × ℤ) : ℝ := (16*C) * (v z.1 * v z.2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv : Summable v := by
    simpa [v, one_div] using TiltedIsing.Impl.Height.summable_inv_one_add_abs_sq
  have hU : Summable u :=
    (hv.mul_of_nonneg hv (fun _ => by dsimp [v]; positivity)
      (fun _ => by dsimp [v]; positivity)).mul_left _
  refine ⟨u, hU, ?_⟩
  intro T hT x hx n
  let y := referencePairCoordinates.symm (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))
  have hy (i : Fin 2) : |y.ofLp i| ≤ ‖y‖ := PiLp.norm_apply_le y i
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hc (w z : ℝ) (hw : |w| ≤ T/2) (hyz : |w + T*z| ≤ ‖y‖) :
      1 + |z| ≤ 2 * (1 + ‖y‖) := by
    have ha := abs_add_le (w+T*z) (-w)
    rw [← sub_eq_add_neg, show w+T*z-w = T*z by ring, abs_mul, abs_of_pos ht, abs_neg] at ha
    have hz : |z| ≤ ‖y‖ + 1/2 := by
      by_contra! hn
      have hp := mul_lt_mul_of_pos_left hn ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (norm_nonneg y)]
    linarith [norm_nonneg y]
  have h0 := hc x.1 (n.1 : ℝ) ((norm_fst_le x).trans hx) (by simpa [y, referencePairCoordinates] using hy 0)
  have h1 := hc x.2 (n.2 : ℝ) ((norm_snd_le x).trans hx) (by simpa [y, referencePairCoordinates] using hy 1)
  have hb : (1 + ‖y‖)^4 * ‖F y‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl F y)
  have hp : (1 + |(n.1 : ℝ)|)^2 * (1 + |(n.2 : ℝ)|)^2 ≤ 16*(1 + ‖y‖)^4 := by
    calc
      _ ≤ (2*(1 + ‖y‖))^2 * (2*(1 + ‖y‖))^2 := by gcongr
      _ = _ := by ring
  change ‖F y‖ ≤ u n
  dsimp only [u, v]
  rw [one_div_mul_one_div, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (16*(1 + ‖y‖)^4)*‖F y‖ := by rw [mul_comm ‖F y‖]; gcongr
    _ ≤ 16*C := by rw [mul_assoc]; gcongr

private theorem imageNorms (F : 𝓢(ReferenceSamplingPlane, ℂ)) :
    ∃ B P : ℝ,
      (∫⁻ x : ℝ × ℝ, ‖F (referencePairCoordinates.symm x)‖ₑ) ≤ ENNReal.ofReal B ∧
      ∀ (T : ℝ), 1 ≤ T → ∀ x : ℝ × ℝ, ‖x‖ ≤ T/2 →
        (∑' n : ℤ × ℤ, ‖F (referencePairCoordinates.symm (x + (T*(n.1 : ℝ), T*(n.2 : ℝ))))‖ₑ) ≤
          ENNReal.ofReal P := by
  have hm : MeasurePreserving referencePairCoordinates.symm volume volume :=
    MeasurePreserving.symm referencePairCoordinates.toHomeomorph.toMeasurableEquiv
      measurePreserving_referencePairCoordinates
  have hI := hm.integrable_comp_of_integrable F.integrable
  let B := ∫⁻ x : ℝ × ℝ, ‖F (referencePairCoordinates.symm x)‖ₑ
  have hB : B < ⊤ := hasFiniteIntegral_iff_enorm.mp hI.2
  obtain ⟨u, hu, hBound⟩ := imageMajorant F
  have hNonneg (n : ℤ × ℤ) : 0 ≤ u n :=
    (norm_nonneg _).trans (hBound 1 le_rfl 0 (by simp) n)
  refine ⟨B.toReal, ∑' n, u n, (ENNReal.ofReal_toReal hB.ne).ge, ?_⟩
  intro T hT x hx
  rw [ENNReal.ofReal_tsum_of_nonneg hNonneg hu]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hBound T hT x hx n)

/-- For a fixed square-coordinate position, the nonprincipal Schwartz images disappear as
the side length tends to infinity. -/
theorem packet9SquareSchwartzImageSum_tendsto
    (F : 𝓢(ReferenceSamplingPlane, ℂ)) (x : ℝ × ℝ) :
    Tendsto (fun T : ℝ => ∑' n : ℤ × ℤ,
      F (referencePairCoordinates.symm (x + (T * (n.1 : ℝ), T * (n.2 : ℝ))))) atTop
      (𝓝 (F (referencePairCoordinates.symm x))) := by
  classical
  obtain ⟨u, hu, hBound⟩ := imageMajorant F
  let f (T : ℝ) (n : ℤ × ℤ) := F (referencePairCoordinates.symm
    (x + (T * (n.1 : ℝ), T * (n.2 : ℝ))))
  let f₀ (n : ℤ × ℤ) := if n = 0 then F (referencePairCoordinates.symm x) else 0
  have hPoint (n : ℤ × ℤ) : Tendsto (fun T => f T n) atTop (𝓝 (f₀ n)) := by
    by_cases hn : n = 0
    · subst n
      have hzero (T : ℝ) :
          (T * ((0 : ℤ × ℤ).1 : ℝ), T * ((0 : ℤ × ℤ).2 : ℝ)) = (0 : ℝ × ℝ) := by simp
      simpa only [f, f₀, if_pos rfl, hzero, add_zero] using (tendsto_const_nhds : Tendsto
        (fun _ : ℝ => F (referencePairCoordinates.symm x)) atTop
        (𝓝 (F (referencePairCoordinates.symm x))))
    let v : ℝ × ℝ := (n.1, n.2)
    have hv : v ≠ 0 := by
      intro h
      apply hn
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change (n.1 : ℝ) = 0 at h₁
      change (n.2 : ℝ) = 0 at h₂
      exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    let w := referencePairCoordinates.symm v
    have hw : w ≠ 0 := fun h => hv (referencePairCoordinates.symm.injective
      (h.trans (map_zero referencePairCoordinates.symm).symm))
    have hLinear : Tendsto (fun T : ℝ => referencePairCoordinates.symm x + T • w)
        atTop (Filter.cocompact ReferenceSamplingPlane) := by
      rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have hGrowth : Tendsto (fun T : ℝ => T * ‖w‖ - ‖referencePairCoordinates.symm x‖)
          atTop atTop := by
        simpa only [sub_eq_add_neg, id_eq] using
          tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (norm_pos_iff.mpr hw))
      refine tendsto_atTop_mono' _ ?_ hGrowth
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      calc
        T * ‖w‖ - ‖referencePairCoordinates.symm x‖ =
            ‖T • w‖ - ‖referencePairCoordinates.symm x‖ := by
          rw [norm_smul, Real.norm_of_nonneg hT]
        _ ≤ ‖referencePairCoordinates.symm x + T • w‖ := sub_le_iff_le_add.mpr (by
          simpa only [add_sub_cancel_left] using
            norm_sub_le (referencePairCoordinates.symm x + T • w) (referencePairCoordinates.symm x))
    rw [show f₀ n = 0 from if_neg hn]
    refine (F.tendsto_cocompact.comp hLinear).congr fun T => ?_
    apply congrArg F
    change referencePairCoordinates.symm x + T • referencePairCoordinates.symm v =
      referencePairCoordinates.symm (x + T • v)
    simp only [map_add, map_smul]
  have hDom : ∀ᶠ T : ℝ in atTop, ∀ n, ‖f T n‖ ≤ u n := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * ‖x‖))] with T hT
    exact hBound T ((le_max_left _ _).trans hT) x (by linarith [(le_max_right 1 (2 * ‖x‖)).trans hT])
  have h := tendsto_tsum_of_dominated_convergence hu hPoint hDom
  simpa [f, f₀, tsum_ite_eq] using h

/-- The absolute plane integral and the summable Schwartz image majorant
bound a square-torus profile with its image representation. -/
theorem packet9_periodizedSchwartzProfile_norms_of_images
    (F : 𝓢(ReferenceSamplingPlane, ℂ)) :
    ∃ B P : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ [Fact (0 < T)],
      ∀ (Z : ReferenceUVSquareTorus T → ℂ),
        (∀ z, Z z = ∑' n : ℤ × ℤ, F (referencePairCoordinates.symm
          (referenceUV_squareCellLift T z + (T * (n.1 : ℝ), T * (n.2 : ℝ))))) →
        (∫⁻ z, ‖Z z‖ₑ) ≤ ENNReal.ofReal B ∧ ∀ z, ‖Z z‖ ≤ P := by
  obtain ⟨B, P, hB, hP⟩ := imageNorms F
  refine ⟨B, max P 0, fun T hT inst Z hZ => ⟨?_, ?_⟩⟩
  · have hF : Measurable (fun x : ℝ × ℝ => F (referencePairCoordinates.symm x)) :=
      F.continuous.measurable.comp referencePairCoordinates.symm.continuous.measurable
    exact (wardTerminal_periodizedProfile_lintegral_le T inst.out Z _ hF hZ).trans hB
  · intro z
    rw [hZ, ← ENNReal.ofReal_le_ofReal_iff (le_max_right P 0), ofReal_norm]
    exact enorm_tsum_le_tsum_enorm.trans ((hP T hT _ (mem_closedBall_zero_iff.mp
      (referenceUV_squareCellLift_mem_closedBall T z))).trans
      (ENNReal.ofReal_le_ofReal (le_max_left P 0)))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
