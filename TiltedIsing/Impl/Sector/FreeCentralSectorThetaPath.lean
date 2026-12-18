-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaComparison
public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPhases

import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianShift
import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceRemote
import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianPeriod
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Passing to a character through nonsingular theta factors -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Set
open scoped Classical Topology

noncomputable section

/-- A real path varying the second character while fixing the first. -/
def freeSectorCharacterPath (θ : Circle × Circle) (t : ℝ) : Circle × Circle :=
  θ * freeSectorMomentumPoint (0, 2 * Real.pi * t)

theorem freeSectorCharacterPath_zero (θ : Circle × Circle) :
    freeSectorCharacterPath θ 0 = θ := by
  simp [freeSectorCharacterPath, freeSectorMomentumPoint]

theorem freeSectorCharacterPath_continuous (θ : Circle × Circle) :
    Continuous (freeSectorCharacterPath θ) :=
  continuous_const.mul (freeSectorMomentumPoint_continuous.comp (by fun_prop))

theorem freeSectorCharacterPath_div (θ p : Circle × Circle) (t : ℝ) :
    freeSectorCharacterPath θ t / p = freeSectorCharacterPath (θ / p) t := by
  simp only [freeSectorCharacterPath, div_eq_mul_inv, mul_right_comm]

private theorem exp_thetaArgument (z : Circle) :
    Circle.exp (2 * Real.pi * freeSectorThetaArgument z) = -z := by
  rw [show 2 * Real.pi * freeSectorThetaArgument z = Complex.arg ((-z : Circle) : ℂ) by
    rw [freeSectorThetaArgument, Circle.coe_neg]
    field_simp [Real.pi_ne_zero]]
  exact Circle.exp_arg (-z)

private theorem thetaCorrection_path_eq (z : Circle × Circle) (τ : ℂ) (t : ℝ) :
    freeSectorThetaCorrection (freeSectorCharacterPath z t) τ =
      freeSectorThetaRealPhase (freeSectorThetaArgument z.1) (freeSectorThetaArgument z.2 + t) τ := by
  apply freeSectorThetaCorrection_eq_realPhase
  · simpa [freeSectorCharacterPath, freeSectorMomentumPoint] using exp_thetaArgument z.1
  · rw [mul_add, Circle.exp_add, exp_thetaArgument]
    simp [freeSectorCharacterPath, freeSectorMomentumPoint]

/-- The theta expression is jointly continuous in real phases and upper-half-plane shape. -/
theorem freeSectorThetaRealPhase_continuousAt (p : (ℝ × ℝ) × ℂ) (hp : 0 < p.2.im) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℂ => freeSectorThetaRealPhase q.1.1 q.1.2 q.2) p := by
  let z (q : (ℝ × ℝ) × ℂ) := (q.1.1 : ℂ) * q.2 - (q.1.2 : ℂ)
  have hz : Continuous (fun q => (z q, q.2)) := by dsimp [z]; fun_prop
  have hJac : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => jacobiTheta₂ (z q) q.2) p :=
    (continuousAt_jacobiTheta₂ (z p) hp).comp' (f := fun q => (z q, q.2)) hz.continuousAt
  have he : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => ModularForm.eta q.2) p :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hp).continuousAt.comp continuousAt_snd
  have hExp : Continuous (fun q : (ℝ × ℝ) × ℂ =>
      Complex.exp (Real.pi * Complex.I * q.2 * (q.1.1 : ℂ) ^ 2)) := by fun_prop
  exact ((hJac.mul hExp.continuousAt).div he (ModularForm.eta_ne_zero hp)).norm

/-- Continuity along the character path also holds at a branch endpoint of
the principal arguments, by reading the theta function in real phases. -/
theorem freeSectorThetaCorrection_path_continuous (z : Circle × Circle) {τ : ℂ}
    (hτ : 0 < τ.im) : Continuous (fun t => freeSectorThetaCorrection (freeSectorCharacterPath z t) τ) := by
  simp_rw [thetaCorrection_path_eq]
  rw [continuous_iff_continuousAt]
  intro t
  let p (s : ℝ) : (ℝ × ℝ) × ℂ :=
    ((freeSectorThetaArgument z.1, freeSectorThetaArgument z.2 + s), τ)
  have hp : Continuous p := by dsimp [p]; fun_prop
  exact (freeSectorThetaRealPhase_continuousAt (p t) hτ).comp hp.continuousAt

private theorem jacobiTheta₂_nontrivial_for_shape (T : RGTorusShape) (σ : OpenDensitySimplex) :
    ∃ z : ℂ, jacobiTheta₂ z (freeSectorConformalShape T σ) ≠ 0 := by
  let τ := freeSectorConformalShape T σ
  have hτ : 0 < τ.im := freeSectorConformalShape_im_pos T σ
  by_contra! hzero
  have hF : freeSectorThetaGaussianFactor τ 0 = 0 := by
    simp [freeSectorThetaGaussianFactor, freeSectorThetaRealPhase, τ, hzero]
  have he := freeSectorThetaGaussianFactor_eq T σ 0
  change freeSectorThetaGaussianFactor τ 0 =
    freeSectorShiftedGaussianSum T σ 0 / (‖ModularForm.eta τ‖ ^ 2 * Real.sqrt (2 * τ.im)) at he
  have hpos : 0 < freeSectorShiftedGaussianSum T σ 0 := by
    rw [freeSectorShiftedGaussianSum_eq_tsum]
    obtain ⟨c, _, hc, _, hprec⟩ := freeSectorPrecisionStatement {σ} isCompact_singleton
      (rgTorusShapeNorm T)
    obtain ⟨g, hg, hbound⟩ := freeSectorShiftedGaussianTerm_domination (R := 0) hc
    have hs : Summable (freeSectorShiftedGaussianTerm (freeSectorPrecision T σ) 0) :=
      hg.of_norm_bounded (hbound _ (fun x => (hprec T le_rfl σ rfl x).1) 0 (by simp))
    exact (Real.exp_pos _).trans_le (hs.le_tsum 0 (fun p _ => Real.exp_nonneg _))
  have hz : 0 < ‖ModularForm.eta τ‖ := norm_pos_iff.mpr (ModularForm.eta_ne_zero hτ)
  rw [hF] at he
  exact (div_pos hpos (by positivity : 0 < ‖ModularForm.eta τ‖ ^ 2 * Real.sqrt (2 * τ.im))).ne' he.symm

/-- The correction is positive on a punctured interval of the character
path. Isolated zeros suffice even at a character whose factor vanishes. -/
theorem freeSectorThetaCorrection_path_eventually_pos (T : RGTorusShape) (σ : OpenDensitySimplex)
    (z : Circle × Circle) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      0 < freeSectorThetaCorrection (freeSectorCharacterPath z t) (freeSectorConformalShape T σ) := by
  let τ := freeSectorConformalShape T σ
  have hτ : 0 < τ.im := freeSectorConformalShape_im_pos T σ
  let u : ℂ := (freeSectorThetaArgument z.1 : ℂ) * τ - (freeSectorThetaArgument z.2 : ℂ)
  have hdiff : Differentiable ℂ (fun w => jacobiTheta₂ w τ) :=
    fun w => differentiableAt_jacobiTheta₂_fst w hτ
  obtain ⟨w, hw⟩ := jacobiTheta₂_nontrivial_for_shape T σ
  have han : AnalyticOnNhd ℂ (fun w => jacobiTheta₂ w τ) univ := fun w _ => hdiff.analyticAt w
  have hne : ∀ᶠ v in 𝓝[≠] u, jacobiTheta₂ v τ ≠ 0 :=
    eventually_codiscrete_iff_forall_eventually_nhdsNE.mp
      (han.preimage_zero_mem_codiscrete hw) u
  have hcont : Continuous (fun t : ℝ => u - (t : ℂ)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => u - (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] u) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      simpa using hc
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff, mem_singleton_iff, sub_eq_self, Complex.ofReal_eq_zero] at ht ⊢
      exact ht
  filter_upwards [ht.eventually hne] with t ht
  rw [thetaCorrection_path_eq]
  unfold freeSectorThetaRealPhase
  apply norm_pos_iff.mpr
  refine div_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) (ModularForm.eta_ne_zero hτ)
  convert ht using 2
  push_cast
  dsimp [u]
  ring

/-- The normalized grid product is continuous along the character path.
The reciprocal shift translates the moving grid to a fixed finite grid. -/
theorem freeSectorNormalizedGridProduct_path_continuous (T : RGTorusShape)
    (ρ : OpenDensitySimplex) (θ : Circle × Circle) :
    Continuous (fun t => freeSectorNormalizedGridProduct T ρ (freeSectorCharacterPath θ t)) := by
  let a (t : ℝ) := freeSectorMomentumPoint (freeSectorReciprocalShift T (0, 2 * Real.pi * t))
  have hshift : Continuous (freeSectorReciprocalShift T) := by
    change Continuous (fun u : ℝ × ℝ =>
      (T.basis.i₁₁ * u.1 + T.basis.i₂₁ * u.2, -(T.basis.i₁₂ * u.1 + T.basis.i₂₂ * u.2)))
    fun_prop
  have ha : Continuous a :=
    freeSectorMomentumPoint_continuous.comp (hshift.comp (by fun_prop))
  have he (t : ℝ) :
      (∏ z ∈ freeSectorCharacterGrid T (freeSectorCharacterPath θ t), freeSectorGridSymbol ρ z) =
        ∏ z ∈ freeSectorCharacterGrid T θ, freeSectorGridSymbol ρ (z * a t) := by
    have h (z : Circle × Circle) :
        z * a t ∈ freeSectorCharacterGrid T (freeSectorCharacterPath θ t) ↔
          z ∈ freeSectorCharacterGrid T θ := by
      simp only [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_mul, a,
        freeSectorPeriodHom_shift, freeSectorCharacterPath]
      exact ⟨mul_right_cancel, fun h => by rw [h]⟩
    symm
    apply Finset.prod_nbij' (fun z => z * a t) (fun z => z * (a t)⁻¹)
    · exact fun z hz => (h z).mpr hz
    · intro z hz
      exact (h (z * (a t)⁻¹)).mp (by simpa only [inv_mul_cancel_right] using hz)
    · exact fun z _ => mul_inv_cancel_right z (a t)
    · exact fun z _ => inv_mul_cancel_right z (a t)
    · exact fun _ _ => rfl
  have hs : Continuous (freeSectorGridSymbol ρ) := by
    have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    change Continuous (fun z : Circle × Circle =>
      1 + (freeWeights ρ 1 : ℂ) * (z.1 : ℂ) + (freeWeights ρ 2 : ℂ) * (z.2 : ℂ))
    fun_prop
  simp_rw [freeSectorNormalizedGridProduct, he]
  exact continuous_const.mul ((continuous_finsetProd _ fun z _ =>
    hs.comp (continuous_const.mul ha)).norm)

end

end TiltedIsing.Impl.RG

end
