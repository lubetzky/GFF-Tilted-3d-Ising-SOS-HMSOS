-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualJets
public import TiltedIsing.Impl.Transfer.LastModeMovingResidualSummation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # The actual stopped residual on the reciprocal grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter Set Lozenge Dimers Topology MeasureTheory

/-- Transfer the planar directional Hessian to the periodic residual.
At a chart seam the cutoff vanishes on a neighborhood. -/
theorem lastMode_periodicResidual_hessian_of_planar
    (D : AdaptedInfraredCutoffData) (Z : ℕ → ℝ) (hZpos : ∀ k, 0 < Z k)
    {ε B : ℝ} (hB : 0 ≤ B)
    (hplanar : ∀ j : ℕ,
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ), q ≠ 0 →
      let f := fun t : ℝ => lastModeGridQuadraticLog D (Z j) (z j) j ν (q + t • v) -
        lastModeGridSmoothLog D (z j) j (q + t • v)
      ‖iteratedDeriv 2 f 0‖ ≤ B * |z j| * (Z j)⁻¹ * ‖v‖^2 / ‖q‖) :
    ∀ j : ℕ,
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ) (t : ℝ),
      let p := rgFourierProjection (D.shell.p ν)
      let g := lastModePeriodicLogResidual D (Z j) (z j) j
      rgFourierProjection (q + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun u : ℝ => g ν (rgFourierProjection (q + u • v))) t‖ ≤
          (B * |z j| * (Z j)⁻¹) * ‖v‖^2 / dist (rgFourierProjection (q + t • v)) p := by
  intro j z hz ν q v t p g hne
  let p₀ := D.shell.p ν
  let x := q + t • v
  let f := fun a => lastModeGridQuadraticLog D (Z j) (z j) j ν a -
    lastModeGridSmoothLog D (z j) j a
  let F := fun a : ℝ × ℝ => g ν (rgFourierProjection a)
  let G := fun u : ℝ => F (q + u • v)
  let G' := fun u : ℝ => F (x + u • v)
  have hG : G' = fun u => G (u + t) := by
    funext u
    change F (x + u • v) = F (q + (u + t) • v)
    apply congrArg F
    dsimp only [x]
    rw [add_smul, add_comm (u • v), add_assoc]
  have hshift : iteratedDeriv 2 G' 0 = iteratedDeriv 2 G t := by
    rw [hG, iteratedDeriv_comp_add_const]
    simp
  change ‖iteratedDeriv 2 G t‖ ≤ _
  rw [← hshift]
  have hF (a : ℝ × ℝ) : F a = f (physicalTorusChartDifference a p₀) := by
    dsimp only [F, g, lastModePeriodicLogResidual, p₀, f]
    rw [lastModeCenteredMomentum_projection_sub]
  have hline : Continuous (fun u : ℝ => x + u • v) := by fun_prop
  by_cases hseam : physicalChartFloorCoordinate1 p₀ x = (⌊physicalChartFloorCoordinate1 p₀ x⌋ : ℤ) ∨
      physicalChartFloorCoordinate2 p₀ x = (⌊physicalChartFloorCoordinate2 p₀ x⌋ : ℤ)
  · let R := 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j
    have hR₀ : 0 ≤ R := mul_nonneg (by positivity)
      (div_nonneg D.shell.dStar.property.le (by positivity))
    have hR : R < Real.pi :=
      (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell j)
        (by positivity)).trans_lt (lastMode_adaptedCutoff_radius_lt_pi D)
    have hout : ∀ᶠ y in 𝓝 x, R < ‖physicalTorusChartDifference y p₀‖ := by
      rcases hseam with h | h
      · filter_upwards [physicalTorusChartDifference_firstCoord_eventually_outside
          x p₀ R hR₀ hR h] with y hy
        rw [← Real.norm_eq_abs] at hy
        exact hy.trans_le (norm_fst_le _)
      · filter_upwards [physicalTorusChartDifference_secondCoord_eventually_outside
          x p₀ R hR₀ hR h] with y hy
        rw [← Real.norm_eq_abs] at hy
        exact hy.trans_le (norm_snd_le _)
    have hzero : F =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hout] with y hy
      rw [hF]
      let b := physicalTorusChartDifference y p₀
      have hχ : adaptedInfraredCutoff D j b = 0 :=
        (lastMode_adaptedCutoff_bounds D j b).2.2 hy
      change f b = 0
      by_cases hb : b = 0 <;> simp [f, lastModeGridQuadraticLog, lastModeGridSmoothLog, hb, hχ]
    have hzero' : G' =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) :=
      hzero.comp_tendsto (by simpa only [zero_smul, add_zero] using (hline.continuousAt (x := 0)).tendsto)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hzero'.deriv.deriv_eq]
    simp only [deriv_const', norm_zero]
    have hZ : 0 < Z j := hZpos j
    exact div_nonneg (by positivity) dist_nonneg
  · obtain ⟨m, n, hx, hloc⟩ := physicalTorusChartDifference_eventually_affine x p₀
      (fun h => hseam (Or.inl h)) (fun h => hseam (Or.inr h))
    let a := physicalTorusChartDifference x p₀
    have ha : ‖a‖ = dist (rgFourierProjection x) p := by
      dsimp only [a, p, p₀]
      rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub]
    have hane : a ≠ 0 := by
      apply norm_pos_iff.mp
      rw [ha]
      exact dist_pos.mpr hne
    have htend : Tendsto (fun u : ℝ => x + u • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (hline.continuousAt (x := 0)).tendsto
    have hloc' : G' =ᶠ[𝓝 (0 : ℝ)] fun u => f (a + u • v) := by
      filter_upwards [htend.eventually hloc] with u hu
      rw [show G' u = F (x + u • v) from rfl, hF, hu]
      apply congrArg f
      change _ = physicalTorusChartDifference x p₀ + u • v
      rw [hx]
      abel
    have he : iteratedDeriv 2 G' 0 = iteratedDeriv 2 (fun u : ℝ => f (a + u • v)) 0 := by
      simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ]
      exact hloc'.deriv.deriv_eq
    rw [he, ← ha]
    exact hplanar j hz ν a v hane

/-- The directional Hessian bound of the proof of Proposition 5.37 [`prop:last-mode-source-formula`] on the physical
Fourier torus. The periodic residual is locally zero at a chart seam. -/
theorem LastModeMatchedDispersion.residual_hessian_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    ∃ ε > 0, ∃ B > 0, ∀ j : ℕ,
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ) (t : ℝ),
      let p := rgFourierProjection (M.infrared.shell.p ν)
      let g := lastModePeriodicLogResidual M.infrared (Z j) (z j) j
      rgFourierProjection (q + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun u : ℝ => g ν (rgFourierProjection (q + u • v))) t‖ ≤
          (B * |z j| * (Z j)⁻¹) * ‖v‖^2 / dist (rgFourierProjection (q + t • v)) p := by
  obtain ⟨ε, hε, B, hB, hplanar⟩ := M.planarResidual_hessian_of_smallRatios
  exact ⟨ε, hε, B, hB, lastMode_periodicResidual_hessian_of_planar M.infrared M.bulk.referenceNormalization
    M.bulk.referenceNormalization_pos hB.le hplanar⟩

/-- The physical-torus directional Hessian bound has a common constant
over the fixed exact-zero family used at the moving first integration
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_periodicResidual_hessian_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ ε > 0, ∃ B > 0,
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ j : ℕ,
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) → ∀ (ν : Fin 2) (q v : ℝ × ℝ) (t : ℝ),
      let p := rgFourierProjection (M.infrared.shell.p ν)
      let g := lastModePeriodicLogResidual M.infrared (Z j) (z j) j
      rgFourierProjection (q + t • v) ≠ p →
        ‖iteratedDeriv 2 (fun u : ℝ => g ν (rgFourierProjection (q + u • v))) t‖ ≤
          (B * |z j| * (Z j)⁻¹) * ‖v‖^2 / dist (rgFourierProjection (q + t • v)) p := by
  obtain ⟨ε, hε, B, hB, hplanar⟩ := lastMode_planarResidual_hessian_of_matchedFamily F
  exact ⟨ε, hε, B, hB, fun a {_ _ _ _} M hp hc =>
    lastMode_periodicResidual_hessian_of_planar M.infrared M.bulk.referenceNormalization
      M.bulk.referenceNormalization_pos hB.le (hplanar a M hp hc)⟩

/-- The stopped-prefix residual grid error in the proof of Proposition 5.37 [`prop:last-mode-source-formula`] for the
actual matched shell history. The Hessian input is supplied by its
directional dispersion and cutoff jets. -/
theorem LastModeMatchedDispersion.residualGrid_prefix_le_of_smallRatios
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {H b : ℝ}
    (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K N₀ : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ) (J : ℕ), b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k < J, |z k| ≤ η) →
      ∀ (x : FourierTorus → ℝ × ℝ), (∀ k, rgFourierProjection (x k) = k) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f j ν q := lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν q -
        lastModeGridSmoothLog M.infrared (z j) j q
      let g j := lastModePeriodicLogResidual M.infrared (Z j) (z j) j
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
        f j a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) *
            ∑ j ∈ Finset.range J, ∑ ν : Fin 2, ∫ k, g j ν k‖ ≤ K * η := by
  obtain ⟨ε, hε, B, hB, hh⟩ := M.residual_hessian_of_smallRatios
  obtain ⟨η₀, K, N₀, hη₀, hK, hsum⟩ := M.residualGrid_prefix_le_of_hessian hH hb hB.le
  refine ⟨min ε η₀, K, N₀, lt_min hε hη₀, hK, ?_⟩
  intro T hshape hN hlarge y J hstop η hη hηmin Z z hz x hx _ Γ τ f g
  apply hsum T hshape hN hlarge y J hstop η hη (hηmin.trans (min_le_right _ _)) hz x hx
  intro j hj ν q v t p hne
  exact hh j (fun k hk => (hz k (hk.trans_lt hj)).trans
    (hηmin.trans (min_le_left _ _))) ν q v t hne

end TiltedIsing.Impl.Transfer
