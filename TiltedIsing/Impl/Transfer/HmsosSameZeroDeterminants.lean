-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
public import TiltedIsing.Impl.Sector.FreeCentralSectorComparisonSum
import TiltedIsing.Impl.Sector.FreeCentralSectorCellStencil
import TiltedIsing.Impl.Transfer.FreeWeightZeroIdentity
import Mathlib.Analysis.Calculus.Taylor
import TiltedIsing.Impl.RG.DressedDispersionShellFamily
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Centered logarithmic comparison at the tuned HMSOS weights -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open Filter MeasureTheory Set Topology
open scoped BigOperators Classical ContDiff

noncomputable section

/-- The logarithmic ratio on the Fourier torus (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]).
At a common zero it has the value prescribed in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
def hmsosTunedGridLogRatio (ρ : OpenDensitySimplex) (P : PhysicalDispersionSetup)
    (z : Circle × Circle) : ℂ :=
  let k := freeSectorPrincipalAngles z
  let μ := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k
  if μ = 0 then 0 else Complex.log (physicalDressedDispersion P k / μ)

private theorem principalAngles_mem_momentumSquare (z : Circle × Circle) :
    freeSectorPrincipalAngles z ∈ momentumSquare := by
  obtain ⟨h₁, h₂⟩ := freeSectorPrincipalAngles_mem z
  exact ⟨⟨h₁.1.le, h₁.2⟩, ⟨h₂.1.le, h₂.2⟩⟩

private theorem nativeFreeSymbol_uniform_lower (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ ∈ Q, ∀ k ∈ momentumSquare,
      c * freeZeroDistance (openDensitySimplexReverse ρ) k ≤
        ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ := by
  have hrev : Continuous openDensitySimplexReverse := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val
  let S := openDensitySimplexReverse '' Q
  have hS : IsCompact S := hQ.image hrev
  obtain ⟨c, hc, hlower⟩ := freeDispersion_uniform_global_lower S hS
  by_cases hne : S.Nonempty
  · have hs (i : Fin 3) : Continuous (fun σ : OpenDensitySimplex => densitySineWeight σ i) :=
      Real.continuous_sin.comp (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
    have ha : Continuous (fun σ : OpenDensitySimplex => (densityLiquidWeights σ).a) :=
      (hs 0).div ((hs 0).max ((hs 1).max (hs 2))) (fun σ => (densitySineMaximum_pos σ).ne')
    obtain ⟨σ₀, _, hmin⟩ := hS.exists_isMinOn hne ha.continuousOn
    let a₀ := (densityLiquidWeights σ₀).a
    have ha₀ : 0 < a₀ := (densityLiquidWeights σ₀).a_pos
    refine ⟨a₀ * c, mul_pos ha₀ hc, fun ρ hρ k hk => ?_⟩
    let σ := openDensitySimplexReverse ρ
    have hσ : σ ∈ S := ⟨ρ, hρ, rfl⟩
    change (a₀ * c) * freeZeroDistance σ k ≤ ‖kasteleynSymbol (densityLiquidWeights σ) k‖
    rw [densityLiquid_symbol, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (densityLiquidWeights σ).a_pos, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hlower σ hσ k hk) ha₀.le).trans
      (mul_le_mul_of_nonneg_right (hmin hσ) (norm_nonneg _))
  · exact ⟨1, zero_lt_one, fun ρ hρ => (hne ⟨openDensitySimplexReverse ρ, ρ, hρ, rfl⟩).elim⟩

private theorem tunedDispersionSub_norm_le_distance
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (ht : CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P)
    {k : ℝ × ℝ} (hk : k ∈ momentumSquare) :
    ‖physicalDressedDispersion P k - kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ ≤
      (C₁ * coefficientRgMovingScale C₀ c₀ β) *
        freeZeroDistance (openDensitySimplexReverse ρ) k := by
  let d := C₁ * coefficientRgMovingScale C₀ c₀ β
  let p := coefficientRgOrientedFermiMomentum ρ
  let g := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
  let h := fun q => physicalDressedDispersion P q - g q
  obtain ⟨D, _, hD, _⟩ := ht.1
  have hdif : Differentiable ℝ h := by
    have hdisp : physicalDressedDispersion P = D.shell.D := (funext hD).symm
    dsimp only [h]
    rw [hdisp]
    apply (D.shell.D_gevreyTwo.1.differentiable (by simp)).sub
    dsimp only [g, kasteleynSymbol]
    fun_prop [kasteleynSymbol]
  have hbnd (q : ℝ × ℝ) (hq : q ∈ momentumSquare) : ‖fderiv ℝ h q‖ ≤ d := by
    have hnonneg : 0 ≤ coefficientRgLiquidWeightRatioDistance w ρ := norm_nonneg _
    have hh := (le_add_of_nonneg_left hnonneg).trans (ht.2.2 1 (by decide) q hq)
    simpa only [CoefficientRgDressedDispersionC3Deviation, norm_iteratedFDeriv_one, h, g, d] using hh
  have hd : 0 ≤ d := (norm_nonneg _).trans (hbnd k hk)
  have hr := freeFermiMomentum_ranges (openDensitySimplexReverse ρ)
  change (0 < p.1 ∧ p.1 < Real.pi) ∧ (-Real.pi < p.2 ∧ p.2 < 0) at hr
  have hp : p ∈ momentumSquare := ⟨⟨by linarith [Real.pi_pos, hr.1.1], hr.1.2.le⟩,
    ⟨hr.2.1.le, by linarith [Real.pi_pos, hr.2.2]⟩⟩
  have hn : -p ∈ momentumSquare :=
    ⟨⟨by change -Real.pi ≤ -p.1; linarith [hr.1.2],
      by change -p.1 ≤ Real.pi; linarith [Real.pi_pos, hr.1.1]⟩,
      ⟨by change -Real.pi ≤ -p.2; linarith [Real.pi_pos, hr.2.2],
      by change -p.2 ≤ Real.pi; linarith [hr.2.1]⟩⟩
  have hseg (q : ℝ × ℝ) (hq : q ∈ momentumSquare) (hzero : q = p ∨ q = -p) :
      ‖h k‖ ≤ d * momentumNorm (k - q) := by
    have hz : h q = 0 := sub_eq_zero.mpr
      (((ht.2.1 q hq).mpr hzero).trans (((coefficientRgOrientedFreeSymbol_zero_iff ρ q hq).mpr hzero).symm))
    have hconv : Convex ℝ momentumSquare := (convex_Icc _ _).prod (convex_Icc _ _)
    have hm := hconv.norm_image_sub_le_of_norm_fderiv_le (fun _ _ => hdif _) hbnd hq hk
    rw [hz, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hd)
  change ‖h k‖ ≤ d * min (momentumNorm (k - p)) (momentumNorm (k - -p))
  rw [mul_min_of_nonneg _ _ hd, le_min_iff]
  exact ⟨hseg p hp (Or.inl rfl), hseg (-p) hn (Or.inr rfl)⟩

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. The compact density set and the
tuning constants determine the log-ratio bound and the temperature threshold.
The bound holds on the entire Fourier torus, including the assigned value
at common zeros. The torus shape, twist and counts play no role. -/
theorem hmsosTunedGridLogRatio_uniform_bound (Q : Set OpenDensitySimplex) (hQ : IsCompact Q)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
        {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P →
          ∀ z, ‖hmsosTunedGridLogRatio ρ P z‖ ≤ B * coefficientRgMovingScale C₀ c₀ β := by
  obtain ⟨c, hc, hlower⟩ := nativeFreeSymbol_uniform_lower Q hQ
  let B := C₁ / c
  have hB : 0 < B := div_pos hC₁ hc
  refine ⟨(3 / 2) * B, by positivity, ?_⟩
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  have hexp := Real.tendsto_exp_atBot.comp
    (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
  have hlim : Tendsto (fun β : ℝ => B * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using (hexp.const_mul C₀).const_mul B
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with β hβ
  intro F hb ξ hξ MP ρ w P hρ ht z
  let k := freeSectorPrincipalAngles z
  let μ := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k
  let D := physicalDressedDispersion P k
  let δ := coefficientRgMovingScale C₀ c₀ β
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  change ‖if μ = 0 then 0 else Complex.log (D / μ)‖ ≤ 3 / 2 * B * δ
  by_cases hμ : μ = 0
  · rw [ite_eq_left hμ, norm_zero]
    positivity
  rw [ite_eq_right hμ]
  have hadd : D / μ = 1 + (D - μ) / μ := by rw [sub_div, div_self hμ]; ring
  have hratio : ‖(D - μ) / μ‖ ≤ B * δ := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr hμ)).mpr
    calc
      ‖D - μ‖ ≤ C₁ * δ * freeZeroDistance (openDensitySimplexReverse ρ) k :=
        tunedDispersionSub_norm_le_distance ht (principalAngles_mem_momentumSquare z)
      _ = (B * δ) * (c * freeZeroDistance (openDensitySimplexReverse ρ) k) := by
        dsimp only [B]
        field_simp [hc.ne']
      _ ≤ (B * δ) * ‖μ‖ := mul_le_mul_of_nonneg_left
        (hlower ρ hρ k (principalAngles_mem_momentumSquare z)) (mul_nonneg hB.le hδ)
  rw [hadd, mul_assoc]
  exact (Complex.norm_log_one_add_half_le_self (hratio.trans hβ.le)).trans
    (mul_le_mul_of_nonneg_left hratio (by norm_num))

/-- The two real components used by the centered reciprocal stencil. -/
def hmsosTunedGridLogPart (ρ : OpenDensitySimplex) (P : PhysicalDispersionSetup)
    (imaginary : Bool) (z : Circle × Circle) : ℝ :=
  if imaginary then (hmsosTunedGridLogRatio ρ P z).im else (hmsosTunedGridLogRatio ρ P z).re

private theorem abs_gridLogPart_le_norm (ρ : OpenDensitySimplex) (P : PhysicalDispersionSetup)
    (imaginary : Bool) (z : Circle × Circle) :
    |hmsosTunedGridLogPart ρ P imaginary z| ≤ ‖hmsosTunedGridLogRatio ρ P z‖ := by
  cases imaginary
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

/-- The bounded log ratio gives the near-cell estimate, also at singular
twists. The bound holds for either component and requires no exclusion of
nodes from the cell or its stencil samples. This cell estimate is a step of the Lean proof of the
product comparison in Lemma 5.38 [`lem:deleted-determinant-comparison`]; the paper's proof uses Fourier
summation on the shifted grid instead. -/
theorem hmsosTunedGridLogPart_stencil_le_of_uniform_bound
    (ρ : OpenDensitySimplex) (P : PhysicalDispersionSetup) {e : ℝ}
    (he : ∀ z, ‖hmsosTunedGridLogRatio ρ P z‖ ≤ e)
    (T : RGTorusShape) (z : Circle × Circle) (imaginary : Bool) :
    let f := hmsosTunedGridLogPart ρ P imaginary ∘ freeSectorReciprocalCellPoint T z
    |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤ 2 * e := by
  let f := hmsosTunedGridLogPart ρ P imaginary ∘ freeSectorReciprocalCellPoint T z
  have h (u : ℝ × ℝ) : |f u| ≤ e := (abs_gridLogPart_le_norm _ _ _ _).trans (he _)
  exact freeSectorOffsetStencil_sub_mean_le_of_ae f (h 0) (fun _ => h _) (fun _ => h _)
    (Eventually.of_forall h)

private theorem dressedGridDispersion_momentumPoint (P : PhysicalDispersionSetup) (k : ℝ × ℝ) :
    physicalDressedDispersion P (freeSectorPrincipalAngles (freeSectorMomentumPoint k)) =
      physicalDressedDispersion P k := by
  let q := freeSectorPrincipalAngles (freeSectorMomentumPoint k)
  have h := freeSectorMomentumPoint_principalAngles (freeSectorMomentumPoint k)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (congrArg Prod.fst h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (congrArg Prod.snd h)
  have hq : q = k + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    apply Prod.ext
    · change q.1 = k.1 + 2 * Real.pi * (m : ℝ)
      change q.1 = k.1 + _ at hm
      linarith only [hm]
    · change q.2 = k.2 + 2 * Real.pi * (n : ℝ)
      change q.2 = k.2 + _ at hn
      linarith only [hn]
  change physicalDressedDispersion P q = _
  rw [hq, physicalDressedDispersion_periodic]

private theorem nativeFreeGridSymbol_eq (ρ : OpenDensitySimplex) (z : Circle × Circle) :
    kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) (freeSectorPrincipalAngles z) =
      ((coefficientRgOrientedFreeWeights ρ).a : ℂ) *
        freeSectorGridSymbol (openDensitySimplexReverse ρ) z := by
  rw [coefficientRgOrientedFreeWeights, densityLiquid_symbol, ← freeSectorGridSymbol_momentumPoint,
    freeSectorMomentumPoint_principalAngles]

private theorem hmsosTunedGridLogRatio_momentumPoint (ρ : OpenDensitySimplex)
    (P : PhysicalDispersionSetup) (k : ℝ × ℝ) :
    hmsosTunedGridLogRatio ρ P (freeSectorMomentumPoint k) =
      let μ := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k
      if μ = 0 then 0 else Complex.log (physicalDressedDispersion P k / μ) := by
  rw [hmsosTunedGridLogRatio, nativeFreeGridSymbol_eq, freeSectorGridSymbol_momentumPoint,
    dressedGridDispersion_momentumPoint, coefficientRgOrientedFreeWeights, densityLiquid_symbol]

/-- The finite-product identity of the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`] before estimating the
logarithmic sum. The finite set can be the full grid or the grid with the
retained modes deleted. A common zero gives a zero factor on each side. -/
theorem hmsosTunedGridProduct_eq_exp_sum
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (ht : CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P)
    (S : Finset (Circle × Circle)) :
    (∏ z ∈ S, physicalDressedDispersion P (freeSectorPrincipalAngles z)) =
      Complex.exp (∑ z ∈ S, hmsosTunedGridLogRatio ρ P z) *
        ∏ z ∈ S, kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) (freeSectorPrincipalAngles z) := by
  rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro z _
  let k := freeSectorPrincipalAngles z
  let μ := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k
  let D := physicalDressedDispersion P k
  have hsame : D = 0 ↔ μ = 0 := (ht.2.1 k (principalAngles_mem_momentumSquare z)).trans
    (coefficientRgOrientedFreeSymbol_zero_iff ρ k (principalAngles_mem_momentumSquare z)).symm
  change D = Complex.exp (if μ = 0 then 0 else Complex.log (D / μ)) * μ
  by_cases hμ : μ = 0
  · rw [hμ, mul_zero]
    exact hsame.mpr hμ
  rw [ite_eq_right hμ, Complex.exp_log (div_ne_zero (mt hsame.mp hμ) hμ), div_mul_cancel₀ _ hμ]

private theorem hmsosTunedGridLogRatio_measurable (ρ : OpenDensitySimplex)
    (P : PhysicalDispersionSetup) (hcont : Continuous (physicalDressedDispersion P)) :
    Measurable (hmsosTunedGridLogRatio ρ P) := by
  let k := freeSectorPrincipalAngles
  let μ := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) ∘ k
  have hcoe : Measurable (fun z : Circle => (z : ℂ)) :=
    Continuous.measurable (f := fun z : Circle => (z : ℂ)) continuous_subtype_val
  have hk : Measurable k := ((Complex.measurable_arg.comp hcoe).comp measurable_fst).prodMk
    ((Complex.measurable_arg.comp hcoe).comp measurable_snd)
  have hμ : Measurable μ := by
    refine (show Continuous (kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)) by
      fun_prop [kasteleynSymbol]).measurable.comp hk
  have hD : Measurable (physicalDressedDispersion P ∘ k) := hcont.measurable.comp hk
  exact Measurable.ite (p := fun z => μ z = 0) (hμ (measurableSet_singleton (0 : ℂ)))
    measurable_const (Complex.measurable_log.comp (hD.div hμ))

/-- The far cells require a cubic stencil remainder for both real
components of the log ratio. This is a step of the Lean proof of the product comparison in
Lemma 5.38 [`lem:deleted-determinant-comparison`]; the paper's proof uses Fourier summation on the shifted
grid instead. Constants precede the tori and tuned outputs. -/
def HmsosTunedLogRatioFarStencil : Prop :=
  ∀ (Q : Set OpenDensitySimplex), IsCompact Q → ∀ (H C₀ c₀ C₁ : ℝ),
    0 < C₀ → 0 < c₀ → 0 < C₁ → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
        {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P →
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
          ∀ (θ z : Circle × Circle), z ∈ freeSectorCharacterGrid T θ →
            let d := (T.scale : ℝ) * freeSectorNodeDistance (openDensitySimplexReverse ρ) z
            4 * max 1 H * Real.pi < d → ∀ imaginary : Bool,
              let f := hmsosTunedGridLogPart ρ P imaginary ∘ freeSectorReciprocalCellPoint T z
              |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤
                (B * coefficientRgMovingScale C₀ c₀ β) * d⁻¹ ^ 3

private theorem tunedLogRatio_jet
    {D g : ℝ → ℂ} (hD : ContDiff ℝ 3 D) (hg : ContDiff ℝ 3 g) {t : ℝ}
    (hg₀ : g t ≠ 0) (hslit : D t / g t ∈ Complex.slitPlane) :
    let u := fun s => Complex.log (D s / g s)
    let J := fun (f : ℝ → ℂ) j s => iteratedDeriv j f s / f s
    let K := fun f s => J f 3 s - 3 * (J f 2 s * J f 1 s) + 2 * (J f 1 s) ^ 3
    iteratedDeriv 3 u t = K D t - K g t := by
  let u := fun s => Complex.log (D s / g s)
  let J := fun (f : ℝ → ℂ) j s => iteratedDeriv j f s / f s
  have hnear (s : ℝ) (hs : g s ≠ 0) (hsl : D s / g s ∈ Complex.slitPlane) :
      ∀ᶠ r in 𝓝 s, g r ≠ 0 ∧ D r / g r ∈ Complex.slitPlane :=
    (hg.continuous.continuousAt.eventually_ne hs).and
      ((hD.continuous.continuousAt.div hg.continuous.continuousAt hs).eventually
        (Complex.isOpen_slitPlane.mem_nhds hsl))
  have h₁ (s : ℝ) (hs : g s ≠ 0) (hsl : D s / g s ∈ Complex.slitPlane) :
      deriv u s = J D 1 s - J g 1 s := by
    have hn := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hsl)).1
    have hq := (hD.differentiable (by norm_num) s).hasDerivAt.div
      (hg.differentiable (by norm_num) s).hasDerivAt hs
    change deriv (Complex.log ∘ (D / g)) s = _
    rw [((Complex.hasStrictFDerivAt_log_real hsl).hasFDerivAt.comp_hasDerivAt s hq).deriv]
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, J, iteratedDeriv_one]
    field_simp [hn, hs]
  have hJ {f : ℝ → ℂ} (hf : ContDiff ℝ 3 f) (j : ℕ) (hj : j < 3)
      (s : ℝ) (hs : f s ≠ 0) :
      HasDerivAt (J f j) (J f (j + 1) s - J f j s * J f 1 s) s := by
    have hd : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f s) s := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast hj) s).hasDerivAt
    convert hd.div (hf.differentiable (by norm_num) s).hasDerivAt hs using 1
    simp only [J, iteratedDeriv_one]
    field_simp
  have h₂ (s : ℝ) (hs : g s ≠ 0) (hsl : D s / g s ∈ Complex.slitPlane) :
      iteratedDeriv 2 u s =
        (J D 2 s - (J D 1 s) ^ 2) - (J g 2 s - (J g 1 s) ^ 2) := by
    have hn := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hsl)).1
    have he : deriv u =ᶠ[𝓝 s] fun r => J D 1 r - J g 1 r :=
      (hnear s hs hsl).mono fun r hr => h₁ r hr.1 hr.2
    rw [show iteratedDeriv 2 u = deriv (iteratedDeriv 1 u) from iteratedDeriv_succ,
      iteratedDeriv_one]
    simpa only [Nat.reduceAdd, pow_two] using
      (((hJ hD 1 (by decide) s hn).sub (hJ hg 1 (by decide) s hs)).congr_of_eventuallyEq he).deriv
  have hn := (div_ne_zero_iff.mp (Complex.slitPlane_ne_zero hslit)).1
  have he : iteratedDeriv 2 u =ᶠ[𝓝 t]
      fun s => (J D 2 s - (J D 1 s) ^ 2) - (J g 2 s - (J g 1 s) ^ 2) :=
    (hnear t hg₀ hslit).mono fun s hs => h₂ s hs.1 hs.2
  have hd (f : ℝ → ℂ) (hf : ContDiff ℝ 3 f) (hs : f t ≠ 0) :=
    (hJ hf 2 (by decide) t hs).sub ((hJ hf 1 (by decide) t hs).pow 2)
  change iteratedDeriv 3 u t = _
  rw [show iteratedDeriv 3 u = deriv (iteratedDeriv 2 u) from iteratedDeriv_succ,
    (((hd D hD hn).sub (hd g hg hg₀)).congr_of_eventuallyEq he).deriv]
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  ring

private theorem tunedRatio_mem_slitPlane {D g : ℂ} (hg : g ≠ 0)
    {ε : ℝ} (hε : ε ≤ 1 / 2) (hsub : ‖D - g‖ ≤ ε * ‖g‖) :
    D / g ∈ Complex.slitPlane := by
  have he : D / g = 1 + (D - g) / g := by rw [sub_div, div_self hg]; ring
  rw [he]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hg)]
  exact hsub.trans_lt ((mul_le_mul_of_nonneg_right hε (norm_nonneg _)).trans_lt (by
    linarith only [norm_pos_iff.mpr hg]))

/-- The third logarithmic derivative retains the small difference of the
symbols and of their first three relative jets. -/
private theorem tunedLogRatio_third_le
    {D g : ℝ → ℂ} (hD : ContDiff ℝ 3 D) (hg : ContDiff ℝ 3 g) {t : ℝ}
    (hg₀ : g t ≠ 0) {ε L : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hL : 0 ≤ L)
    (hsub : ‖D t - g t‖ ≤ ε * ‖g t‖)
    (hjet : ∀ j ∈ ({1, 2, 3} : Finset ℕ), ‖iteratedDeriv j g t‖ ≤ L ^ j * ‖g t‖)
    (hdiff : ∀ j ∈ ({1, 2, 3} : Finset ℕ),
      ‖iteratedDeriv j D t - iteratedDeriv j g t‖ ≤ (ε * L ^ j) * ‖g t‖) :
    ‖iteratedDeriv 3 (fun s => Complex.log (D s / g s)) t‖ ≤ 160 * ε * L ^ 3 := by
  let A := fun j => iteratedDeriv j D t / D t
  let B := fun j => iteratedDeriv j g t / g t
  have hgpos : 0 < ‖g t‖ := norm_pos_iff.mpr hg₀
  have hhalf : ‖g t‖ / 2 ≤ ‖D t‖ := by
    have hm := norm_add_le (g t - D t) (D t)
    rw [sub_add_cancel, norm_sub_rev] at hm
    linarith only [hm, hsub, mul_le_mul_of_nonneg_right hε hgpos.le]
  have hDpos : 0 < ‖D t‖ := (half_pos hgpos).trans_le hhalf
  have hB (j : ℕ) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) : ‖B j‖ ≤ L ^ j := by
    dsimp only [B]
    rw [norm_div, div_le_iff₀ hgpos]
    exact hjet j hj
  have hAB (j : ℕ) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) : ‖A j - B j‖ ≤ 4 * ε * L ^ j := by
    have he : A j - B j =
        (iteratedDeriv j D t - iteratedDeriv j g t - B j * (D t - g t)) / D t := by
      dsimp only [A, B]
      field_simp [hg₀, norm_pos_iff.mp hDpos]
      ring
    rw [he, norm_div, div_le_iff₀ hDpos]
    calc
      _ ≤ ‖iteratedDeriv j D t - iteratedDeriv j g t‖ + ‖B j‖ * ‖D t - g t‖ := by
        rw [← norm_mul]
        exact norm_sub_le _ _
      _ ≤ (ε * L ^ j) * ‖g t‖ + L ^ j * (ε * ‖g t‖) :=
        add_le_add (hdiff j hj) (mul_le_mul (hB j hj) hsub (norm_nonneg _) (pow_nonneg hL _))
      _ = (4 * ε * L ^ j) * (‖g t‖ / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)
  have hA (j : ℕ) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) : ‖A j‖ ≤ 3 * L ^ j := by
    have hm := norm_add_le (A j - B j) (B j)
    rw [sub_add_cancel] at hm
    linarith only [hm, hAB j hj, hB j hj, mul_le_mul_of_nonneg_right hε (pow_nonneg hL j)]
  have hprod : ‖A 2 * A 1 - B 2 * B 1‖ ≤ 16 * ε * L ^ 3 := by
    rw [show A 2 * A 1 - B 2 * B 1 = A 2 * (A 1 - B 1) + (A 2 - B 2) * B 1 by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (3 * L ^ 2) * (4 * ε * L ^ 1) + (4 * ε * L ^ 2) * L ^ 1 :=
        add_le_add (mul_le_mul (hA 2 (by decide)) (hAB 1 (by decide)) (norm_nonneg _) (by positivity))
          (mul_le_mul (hAB 2 (by decide)) (hB 1 (by decide)) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hpow (j : ℕ) (hj : j ≤ 3) : ‖A 1‖ ^ j ≤ (3 * L) ^ j :=
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using hA 1 (by decide)) j
  have hcube : ‖(A 1) ^ 3 - (B 1) ^ 3‖ ≤ 52 * ε * L ^ 3 := by
    rw [show (A 1) ^ 3 - (B 1) ^ 3 =
      (A 1 - B 1) * ((A 1) ^ 2 + A 1 * B 1 + (B 1) ^ 2) by ring, norm_mul]
    have hm : ‖(A 1) ^ 2 + A 1 * B 1 + (B 1) ^ 2‖ ≤ 13 * L ^ 2 := calc
      _ ≤ ‖(A 1) ^ 2‖ + ‖A 1 * B 1‖ + ‖(B 1) ^ 2‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (3 * L) ^ 2 + (3 * L) * L + L ^ 2 := by
        rw [norm_pow, norm_pow, norm_mul]
        have ha : ‖A 1‖ ≤ 3 * L := by simpa using hA 1 (by decide)
        have hb : ‖B 1‖ ≤ L := by simpa using hB 1 (by decide)
        exact add_le_add (add_le_add (hpow 2 (by decide))
          (mul_le_mul ha hb (norm_nonneg _) (by positivity)))
          (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      _ = _ := by ring
    exact (mul_le_mul (hAB 1 (by decide)) hm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [tunedLogRatio_jet hD hg hg₀ (tunedRatio_mem_slitPlane hg₀ hε hsub)]
  change ‖(A 3 - 3 * (A 2 * A 1) + 2 * A 1 ^ 3) -
    (B 3 - 3 * (B 2 * B 1) + 2 * B 1 ^ 3)‖ ≤ _
  rw [show (A 3 - 3 * (A 2 * A 1) + 2 * A 1 ^ 3) - (B 3 - 3 * (B 2 * B 1) + 2 * B 1 ^ 3) =
    (A 3 - B 3) - 3 * (A 2 * A 1 - B 2 * B 1) + 2 * (A 1 ^ 3 - B 1 ^ 3) by ring]
  calc
    _ ≤ ‖A 3 - B 3‖ + ‖3 * (A 2 * A 1 - B 2 * B 1)‖ + ‖2 * (A 1 ^ 3 - B 1 ^ 3)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ 4 * ε * L ^ 3 + 3 * (16 * ε * L ^ 3) + 2 * (52 * ε * L ^ 3) := by
      rw [norm_mul, norm_mul]
      norm_num
      gcongr
      exact hAB 3 (by decide)
    _ ≤ _ := by nlinarith only [mul_nonneg hε₀ (pow_nonneg hL 3)]

private theorem tunedAngularJet_congr {f : (ℝ × ℝ) → ℂ}
    (hf : ∀ x y, freeSectorMomentumPoint x = freeSectorMomentumPoint y → f x = f y)
    (j : ℕ) {x y : ℝ × ℝ} (hxy : freeSectorMomentumPoint x = freeSectorMomentumPoint y) :
    iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j f y := by
  let a := y - x
  have ha : freeSectorMomentumPoint a = 1 := by
    rw [show a = y + -x from sub_eq_add_neg .., freeSectorMomentumPoint_add,
      freeSectorMomentumPoint_neg, hxy, mul_inv_cancel]
  have he : (fun u => f (a + u)) = f := by
    funext u
    apply hf
    rw [freeSectorMomentumPoint_add, ha, one_mul]
  have h := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := f) j a x
  rw [he, show a + x = y from sub_add_cancel ..] at h
  exact h

private theorem nativeFreeSymbol_momentumPoint (ρ : OpenDensitySimplex) (k : ℝ × ℝ) :
    kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
        (freeSectorPrincipalAngles (freeSectorMomentumPoint k)) =
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k := by
  rw [nativeFreeGridSymbol_eq, freeSectorGridSymbol_momentumPoint,
    coefficientRgOrientedFreeWeights, densityLiquid_symbol]

private theorem nativeFreeSymbol_lower_angular {Q : Set OpenDensitySimplex} {c : ℝ} (hc : 0 ≤ c)
    (hlower : ∀ ρ ∈ Q, ∀ k ∈ momentumSquare,
      c * freeZeroDistance (openDensitySimplexReverse ρ) k ≤
        ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖)
    {ρ : OpenDensitySimplex} (hρ : ρ ∈ Q) (k : ℝ × ℝ) :
    c * freeSectorNodeDistance (openDensitySimplexReverse ρ) (freeSectorMomentumPoint k) ≤
      ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ := by
  let z := freeSectorMomentumPoint k
  let q := freeSectorPrincipalAngles z
  have hq : freeSectorMomentumPoint q = z := freeSectorMomentumPoint_principalAngles _
  have hdist (p : ℝ × ℝ) : freeSectorAngularDistance p z ≤ momentumNorm (q - p) :=
    (freeSectorAngularDistance_le_lift hq).trans (momentumProductNorm_le _)
  rw [← nativeFreeSymbol_momentumPoint ρ k]
  exact (mul_le_mul_of_nonneg_left (min_le_min (hdist _) (hdist _)) hc).trans
    (hlower ρ hρ q (principalAngles_mem_momentumSquare z))

private theorem tunedDispersion_retains_angularBounds
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (ht : CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P)
    {Q : Set OpenDensitySimplex} {c : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hlower : ∀ ρ ∈ Q, ∀ k ∈ momentumSquare,
      c * freeZeroDistance (openDensitySimplexReverse ρ) k ≤
        ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖)
    (hρ : ρ ∈ Q) (k : ℝ × ℝ) :
    let g := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
    let D := physicalDressedDispersion P
    let δ := coefficientRgMovingScale C₀ c₀ β
    ‖D k - g k‖ ≤ (C₁ / c * δ) * ‖g k‖ ∧
      ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => D q - g q) k‖ ≤ C₁ * δ := by
  let g := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
  let D := physicalDressedDispersion P
  let δ := coefficientRgMovingScale C₀ c₀ β
  let z := freeSectorMomentumPoint k
  let q := freeSectorPrincipalAngles z
  have hq := principalAngles_mem_momentumSquare z
  have hperiod (x y : ℝ × ℝ) (h : freeSectorMomentumPoint x = freeSectorMomentumPoint y) :
      D x - g x = D y - g y := by
    dsimp only [D, g]
    rw [← dressedGridDispersion_momentumPoint P x, ← nativeFreeSymbol_momentumPoint ρ x,
      h, dressedGridDispersion_momentumPoint, nativeFreeSymbol_momentumPoint]
  constructor
  · change ‖D k - g k‖ ≤ _
    rw [hperiod k q (freeSectorMomentumPoint_principalAngles z).symm,
      ← nativeFreeSymbol_momentumPoint ρ k]
    calc
      _ ≤ (C₁ * δ) * freeZeroDistance (openDensitySimplexReverse ρ) q :=
        tunedDispersionSub_norm_le_distance ht hq
      _ = (C₁ / c * δ) * (c * freeZeroDistance (openDensitySimplexReverse ρ) q) := by
        field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower ρ hρ q hq) (by
        dsimp only [δ, coefficientRgMovingScale]
        positivity)
  · intro j hj
    rw [tunedAngularJet_congr hperiod j (freeSectorMomentumPoint_principalAngles z).symm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (ht.2.2 j hj q hq)

private theorem nativeFreeSymbol_uniform_angularJets :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (w : LiquidHoneycombWeights) (k : ℝ × ℝ) (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (kasteleynSymbol w) k‖ ≤ A := by
  let W := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  let F (s : (ℝ × ℝ × ℝ) × (ℝ × ℝ)) :=
    Complex.ofRealCLM s.1.1 + Complex.ofRealCLM s.1.2.1 * Complex.exp (Complex.I * Complex.ofRealCLM s.2.1) +
      Complex.ofRealCLM s.1.2.2 * Complex.exp (Complex.I * Complex.ofRealCLM s.2.2)
  have hF : ContDiff ℝ 3 F := by dsimp only [F]; fun_prop
  have hS : IsCompact (W ×ˢ momentumSquare) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_Icc.prod isCompact_Icc)
  have hbounds (j : Fin 4) : ∃ C : ℝ, ∀ p ∈ W ×ˢ momentumSquare, ‖iteratedFDeriv ℝ (j : ℕ) F p‖ ≤ C :=
    hS.exists_bound_of_continuousOn
      (hF.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).continuousOn
  choose C hC using hbounds
  refine ⟨1 + ∑ j, |C j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
  intro w k j hj
  let q := freeSectorPrincipalAngles (freeSectorMomentumPoint k)
  let a : ℝ × ℝ × ℝ := (w.a, w.b, w.c)
  have ha : a ∈ W := ⟨⟨w.a_pos.le, (le_max_left _ _).trans_eq w.max_eq_one⟩,
    ⟨w.b_pos.le, ((le_max_left w.b w.c).trans (le_max_right w.a _)).trans_eq w.max_eq_one⟩,
    ⟨w.c_pos.le, ((le_max_right w.b w.c).trans (le_max_right w.a _)).trans_eq w.max_eq_one⟩⟩
  have hper (x y : ℝ × ℝ) (h : freeSectorMomentumPoint x = freeSectorMomentumPoint y) :
      kasteleynSymbol w x = kasteleynSymbol w y := by
    have h₁ := congrArg (fun z : Circle × Circle => (z.1 : ℂ)) h
    have h₂ := congrArg (fun z : Circle × Circle => (z.2 : ℂ)) h
    simp only [freeSectorMomentumPoint, Circle.coe_exp] at h₁ h₂
    simp [kasteleynSymbol, mul_comm Complex.I, h₁, h₂]
  rw [tunedAngularJet_congr hper j (freeSectorMomentumPoint_principalAngles _).symm]
  let g : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) × (ℝ × ℝ) := ContinuousLinearMap.inr ℝ _ _
  let G := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => F ((a, 0) + p)
  have hg : ‖g‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simp [g]
  have hG : ContDiff ℝ 3 G := hF.comp (contDiff_const.add contDiff_id)
  have hGg : G ∘ g = kasteleynSymbol w := by
    funext p
    simp [G, g, F, a, kasteleynSymbol]
  have he : (a, (0 : ℝ × ℝ)) + g q = (a, q) := by simp [g]
  rw [← hGg, g.iteratedFDeriv_comp_right hG q (by exact_mod_cast hj), iteratedFDeriv_comp_add_left, he]
  let i : Fin 4 := ⟨j, Nat.lt_succ_of_le hj⟩
  calc
    _ ≤ ‖iteratedFDeriv ℝ j F (a, q)‖ * ∏ _ : Fin j, ‖g‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j F (a, q)‖ := by
      apply mul_le_of_le_one_right (norm_nonneg _)
      simpa using pow_le_one₀ (norm_nonneg g) hg (n := j)
    _ ≤ C i := hC i _ ⟨ha, principalAngles_mem_momentumSquare _⟩
    _ ≤ |C i| := le_abs_self _
    _ ≤ ∑ i, |C i| := Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

private theorem tuned_iteratedDeriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ℝ × ℝ) → E} (x v : ℝ × ℝ) (t : ℝ)
    (hf : ContDiffAt ℝ 3 f (x + t • v)) {j : ℕ} (hj : j ≤ 3) :
    iteratedDeriv j (fun s : ℝ => f (x + s • v)) t =
      iteratedFDeriv ℝ j f (x + t • v) (fun _ => v) := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let G := fun y => f (x + y)
  have hG : ContDiffAt ℝ 3 G (A t) := hf.comp (A t) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hU, ht, hGU⟩ := hG.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ _), univ_inter] at hGU
  have hV : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ j (G ∘ A) t (fun _ => 1) = _
  rw [← iteratedFDerivWithin_of_isOpen j hV ht,
    A.iteratedFDerivWithin_comp_right hGU hU.uniqueDiffOn hV.uniqueDiffOn ht (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDerivWithin_of_isOpen j hU ht,
    iteratedFDeriv_comp_add_left]
  simp only [A, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]

private theorem tunedLineJet_le {f : (ℝ × ℝ) → ℂ} (hf : ContDiff ℝ 3 f)
    (x v : ℝ × ℝ) (t : ℝ) {j : ℕ} (hj : j ≤ 3) :
    ‖iteratedDeriv j (fun s : ℝ => f (x + s • v)) t‖ ≤
      ‖iteratedFDeriv ℝ j f (x + t • v)‖ * ‖v‖ ^ j := by
  rw [tuned_iteratedDeriv_line x v t hf.contDiffAt hj]
  simpa using (iteratedFDeriv ℝ j f (x + t • v)).le_opNorm (fun _ => v)

private theorem tunedLine_relativeJet_le {a r s : ℝ}
    (ha : 1 ≤ a) (hr : 0 < r) (hr' : r ≤ 1) (hs : 0 ≤ s) {j : ℕ} (hj : 1 ≤ j) :
    a * s ^ j ≤ (a * s / r) ^ j * r := by
  have h₁ : a ≤ a ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ ha hj
  have h₂ : r ^ j ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr.le hr' hj
  calc
    _ ≤ (a * s) ^ j := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h₁ (pow_nonneg hs _)
    _ = (a * s / r) ^ j * r ^ j := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

private theorem tunedRealLine_taylor_le {f : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f t) {M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv 3 f t| ≤ M) :
    |f 1 - (f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2)| ≤ M / 6 := by
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨t, ht, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := f) (n := 2) (by norm_num : (0 : ℝ) ≠ 1)
    (hI ▸ (fun t ht => (hf t ht).contDiffWithinAt : ContDiffOn ℝ 3 f (Icc 0 1)))
  have ht' : t ∈ Icc (0 : ℝ) 1 := hI ▸ uIoo_subset_uIcc_self ht
  have hwithin (j : ℕ) (hj : j ≤ 3) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j f (uIcc 0 1) s = iteratedDeriv j f s := by
    rw [hI]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hf s hs).of_le (by exact_mod_cast hj)) hs
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hpoly : taylorWithinEval f 2 (uIcc 0 1) 0 1 =
      f 0 + deriv f 0 + iteratedDeriv 2 f 0 / 2 := by
    rw [taylorWithinEval_succ (n := 1), taylorWithinEval_succ (n := 0)]
    simp only [Nat.reduceAdd, hwithin 1 (by decide) 0 h₀, hwithin 2 (by decide) 0 h₀, iteratedDeriv_one]
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, smul_eq_mul]
    ring
  rw [hpoly] at hTaylor
  rw [hTaylor]
  norm_num
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right (hM t ht') (by norm_num)

private theorem tunedReciprocal_polynomial (T : RGTorusShape) {f : (ℝ × ℝ) → ℝ}
    (x : ℝ × ℝ) (hf : ContDiffAt ℝ 3 f x) :
    ∃ q : Fin 6 → ℝ, ∀ u : ℝ × ℝ,
      let F := fun t : ℝ => f (x + t • freeSectorReciprocalShift T u)
      F 0 + deriv F 0 + iteratedDeriv 2 F 0 / 2 = freeSectorOffsetQuadratic q u := by
  let a : ℝ × ℝ := (T.basis.i₁₁, -T.basis.i₁₂)
  let b : ℝ × ℝ := (T.basis.i₂₁, -T.basis.i₂₂)
  let L := fderiv ℝ f x
  let Q := fderiv ℝ (fderiv ℝ f) x
  refine ⟨![f x, L a, L b, Q a a / 2, (Q a b + Q b a) / 2, Q b b / 2], ?_⟩
  intro u F
  let v := freeSectorReciprocalShift T u
  have hv : v = u.1 • a + u.2 • b := by
    apply Prod.ext <;> simp [v, a, b, freeSectorReciprocalShift, freeSectorLogWeightTilt] <;> ring
  have hl (j : ℕ) (hj : j ≤ 3) :
      iteratedDeriv j F 0 = iteratedFDeriv ℝ j f x (fun _ => v) := by
    exact (tuned_iteratedDeriv_line x v 0 (by simpa using hf) hj).trans (by simp)
  rw [← iteratedDeriv_one, hl 1 (by decide), hl 2 (by decide),
    iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, show F 0 = f x by simp [F],
    hv]
  simp [freeSectorOffsetQuadratic, L, Q]
  ring

private theorem tunedComplexLog_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D g : E → ℂ} {x : E} (hD : ContDiffAt ℝ 3 D x) (hg : ContDiffAt ℝ 3 g x)
    (hg₀ : g x ≠ 0) (hslit : D x / g x ∈ Complex.slitPlane) :
    ContDiffAt ℝ 3 (fun y => Complex.log (D y / g y)) x := by
  have hlog : ContDiffAt ℂ 3 Complex.log (D x / g x) := Complex.contDiffAt_log hslit
  have hlogReal : ContDiffAt ℝ 3 Complex.log (D x / g x) := ContDiffAt.restrict_scalars ℝ hlog
  simpa only [Function.comp_def, Pi.inv_apply, div_eq_mul_inv] using
    hlogReal.comp x (hD.mul (hg.inv hg₀))

private theorem tunedGridLogPart_far_stencil
    (ρ : OpenDensitySimplex) (P : PhysicalDispersionSetup) (T : RGTorusShape)
    (H : ℝ) (hT : rgTorusShapeNorm T ≤ H) (z : Circle × Circle) (imaginary : Bool)
    {A ε r : ℝ} (hA : 1 ≤ A) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hr : 0 < r) (hr' : r ≤ 1)
    (hlower : let x := freeSectorPrincipalAngles z
              let g := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
              ∀ v : ℝ × ℝ, ‖v‖ ≤ freeSectorFarRadius T H → r ≤ ‖g (x + v)‖)
    (hD : ContDiff ℝ 3 (physicalDressedDispersion P))
    (hrel : ∀ k, ‖physicalDressedDispersion P k -
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ ≤
        ε * ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖)
    (hfree : ∀ k j, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)) k‖ ≤ A)
    (hdiff : ∀ k j, j ≤ 3 →
      CoefficientRgDressedDispersionC3Deviation P ρ j k ≤ ε) :
    let f := hmsosTunedGridLogPart ρ P imaginary ∘ freeSectorReciprocalCellPoint T z
    |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤
      320 * ε * (A * freeSectorFarRadius T H / r) ^ 3 := by
  intro f
  let R := freeSectorFarRadius T H
  let x := freeSectorPrincipalAngles z
  let D := physicalDressedDispersion P
  let g := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
  let L := fun y => Complex.log (D y / g y)
  let part : ℂ →L[ℝ] ℝ := if imaginary then Complex.imCLM else Complex.reCLM
  let Lp := part ∘ L
  let E := 160 * ε * (A * R / r) ^ 3
  have hR : 0 < R := freeSectorFarRadius_pos T H
  have hg : ContDiff ℝ 3 g := by
    dsimp only [g, kasteleynSymbol]
    change ContDiff ℝ 3 (fun k : ℝ × ℝ => _ +
      _ * Complex.exp (Complex.I * Complex.ofRealCLM k.1) +
      _ * Complex.exp (Complex.I * Complex.ofRealCLM k.2))
    fun_prop
  have hpart (a : ℂ) : |part a| ≤ ‖a‖ := by
    cases imaginary
    · exact Complex.abs_re_le_norm a
    · exact Complex.abs_im_le_norm a
  have hne {v : ℝ × ℝ} (hv : ‖v‖ ≤ R) : g (x + v) ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hlower v hv))
  have hlog {v : ℝ × ℝ} (hv : ‖v‖ ≤ R) : ContDiffAt ℝ 3 L (x + v) :=
    tunedComplexLog_contDiffAt hD.contDiffAt hg.contDiffAt (hne hv)
      (tunedRatio_mem_slitPlane (hne hv) hε' (hrel _))
  have hcont₀ : ContDiffAt ℝ 3 Lp x := by
    simpa only [add_zero] using part.contDiff.contDiffAt.comp (x + 0)
      (hlog (by simpa only [norm_zero] using hR.le : ‖(0 : ℝ × ℝ)‖ ≤ R))
  have heq (u : ℝ × ℝ) (hu : ‖freeSectorReciprocalShift T u‖ ≤ R) :
      f u = Lp (x + freeSectorReciprocalShift T u) := by
    have hpoint : freeSectorReciprocalCellPoint T z u =
        freeSectorMomentumPoint (x + freeSectorReciprocalShift T u) := by
      rw [freeSectorMomentumPoint_add, freeSectorMomentumPoint_principalAngles]
      rfl
    change hmsosTunedGridLogPart ρ P imaginary (freeSectorReciprocalCellPoint T z u) = _
    rw [hpoint]
    have he : hmsosTunedGridLogRatio ρ P (freeSectorMomentumPoint (x + freeSectorReciprocalShift T u)) =
        L (x + freeSectorReciprocalShift T u) := by
      rw [hmsosTunedGridLogRatio_momentumPoint]
      exact ite_eq_right (hne hu)
    rw [hmsosTunedGridLogPart, he]
    cases imaginary <;> rfl
  have hnorm {u : ℝ × ℝ} (hu : u ∈ freeSectorPrincipalSquare) :
      ‖freeSectorReciprocalShift T u‖ ≤ R := by
    refine (freeSectorReciprocalShift_norm_of_mem T H hT hu).trans ?_
    exact div_le_div_of_nonneg_right (by gcongr; exact le_max_right 1 H)
      (show 0 ≤ (T.scale : ℝ) by exact_mod_cast T.scale.pos.le)
  have hshift : Continuous (freeSectorReciprocalShift T) := by
    change Continuous (fun u : ℝ × ℝ => freeSectorReciprocalShift T u)
    simp only [freeSectorReciprocalShift, freeSectorLogWeightTilt]
    fun_prop
  have hint : IntegrableOn f freeSectorPrincipalSquare (volume.prod volume) := by
    let U := momentumSquare ∩ {u | ‖freeSectorReciprocalShift T u‖ ≤ R}
    have hU : IsCompact U := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le hshift.norm continuous_const)
    have hcont : ContinuousOn f U := by
      have hc : ContinuousOn (fun u => Lp (x + freeSectorReciprocalShift T u)) U := by
        intro u hu
        have hlp : ContinuousAt Lp (x + freeSectorReciprocalShift T u) :=
          part.continuous.continuousAt.comp (hlog hu.2).continuousAt
        have hi : ContinuousAt (fun a => x + freeSectorReciprocalShift T a) u :=
          ((continuous_const (y := x)).add hshift).continuousAt
        exact (ContinuousAt.comp' (f := fun a => x + freeSectorReciprocalShift T a) hlp hi).continuousWithinAt
      exact hc.congr (fun u hu => heq u hu.2)
    exact (hcont.integrableOn_compact hU).mono_set
      (fun u hu => ⟨Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hu, hnorm hu⟩)
  obtain ⟨q, hq⟩ := tunedReciprocal_polynomial T x hcont₀
  have hTaylor (u : ℝ × ℝ) (hu : ‖freeSectorReciprocalShift T u‖ ≤ R) :
      |f u - freeSectorOffsetQuadratic q u| ≤ E := by
    let v := freeSectorReciprocalShift T u
    let D' := fun t : ℝ => D (x + t • v)
    let g' := fun t : ℝ => g (x + t • v)
    let l := fun t : ℝ => L (x + t • v)
    let F := part ∘ l
    let K := A * ‖v‖ / r
    have happ : ContDiff ℝ 3 (fun t : ℝ => x + t • v) := by fun_prop
    have hDt : ContDiff ℝ 3 D' := hD.comp happ
    have hgt : ContDiff ℝ 3 g' := hg.comp happ
    have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖t • v‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hu
    have hloc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 l t := by
      change ContDiffAt ℝ 3 (L ∘ (fun t : ℝ => x + t • v)) t
      exact (hlog (hv t ht)).comp t happ.contDiffAt
    have hthird (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |iteratedDeriv 3 F t| ≤ E := by
      have hsmall (j : ℕ) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) : 1 ≤ j ∧ j ≤ 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> decide
      have hscaled (j : ℕ) (hj : 1 ≤ j) : A * ‖v‖ ^ j ≤ K ^ j * r :=
        tunedLine_relativeJet_le hA hr hr' (norm_nonneg _) hj
      have hlower' : r ≤ ‖g' t‖ := hlower (t • v) (hv t ht)
      have hjet (j : ℕ) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
          ‖iteratedDeriv j g' t‖ ≤ K ^ j * ‖g' t‖ := calc
        _ ≤ ‖iteratedFDeriv ℝ j g (x + t • v)‖ * ‖v‖ ^ j :=
          tunedLineJet_le hg x v t (hsmall j hj).2
        _ ≤ A * ‖v‖ ^ j :=
          mul_le_mul_of_nonneg_right (hfree _ _ (hsmall j hj).2) (by positivity)
        _ ≤ K ^ j * r := hscaled j (hsmall j hj).1
        _ ≤ _ := mul_le_mul_of_nonneg_left hlower' (by positivity)
      have hpert (j : ℕ) (hj : j ∈ ({1, 2, 3} : Finset ℕ)) :
          ‖iteratedDeriv j D' t - iteratedDeriv j g' t‖ ≤ (ε * K ^ j) * ‖g' t‖ := by
        have hj' := hsmall j hj
        rw [← iteratedDeriv_sub (hDt.contDiffAt.of_le (by exact_mod_cast hj'.2))
          (hgt.contDiffAt.of_le (by exact_mod_cast hj'.2))]
        calc
          _ ≤ CoefficientRgDressedDispersionC3Deviation P ρ j (x + t • v) * ‖v‖ ^ j :=
            tunedLineJet_le (hD.sub hg) x v t hj'.2
          _ ≤ ε * ‖v‖ ^ j := mul_le_mul_of_nonneg_right (hdiff _ _ hj'.2) (by positivity)
          _ ≤ ε * (A * ‖v‖ ^ j) := by
            apply mul_le_mul_of_nonneg_left _ hε
            exact le_mul_of_one_le_left (by positivity) hA
          _ ≤ ε * (K ^ j * r) := mul_le_mul_of_nonneg_left (hscaled j hj'.1) hε
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlower' (by positivity)) hε
      have hj := tunedLogRatio_third_le hDt hgt (hne (hv t ht)) hε hε'
        (show 0 ≤ K by positivity) (hrel _) hjet hpert
      rw [iteratedDeriv_eq_iteratedFDeriv, part.iteratedFDeriv_comp_left (hloc t ht) le_rfl,
        ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ← iteratedDeriv_eq_iteratedFDeriv]
      refine (hpart _).trans (hj.trans ?_)
      dsimp only [K, E]
      gcongr
    have hFt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 F t :=
      part.contDiff.contDiffAt.comp t (hloc t ht)
    have h := tunedRealLine_taylor_le hFt hthird
    have hF₁ : F 1 = f u := by rw [heq u hu]; simp [F, l, Lp, v]
    have hq' : F 0 + deriv F 0 + iteratedDeriv 2 F 0 / 2 = _ := hq u
    rw [hF₁, hq'] at h
    exact h.trans (div_le_self (by positivity) (by norm_num))
  have hz : freeSectorReciprocalShift T (0 : ℝ × ℝ) = 0 := by
    apply Prod.ext <;> simp [freeSectorReciprocalShift, freeSectorLogWeightTilt]
  have hcenter : f 0 = freeSectorOffsetQuadratic q 0 := by
    rw [heq 0 (by rw [hz, norm_zero]; exact hR.le), hz, add_zero, ← hq]
    simp [hz, iteratedDeriv_succ]
  have hstep (b : Bool) : ‖freeSectorReciprocalShift T (freeSectorPeriodStep b)‖ ≤ R :=
    freeSectorReciprocalShift_periodStep_le T H hT b
  rw [abs_sub_comm]
  refine (freeSectorOffsetMean_sub_stencil_le f q hint (show 0 ≤ E by positivity)
    (fun u hu => hTaylor u (hnorm hu)) hcenter (fun b => hTaylor _ (hstep b))
    (fun b => hTaylor _ (by rw [freeSectorReciprocalShift_neg, norm_neg]; exact hstep b))).trans_eq ?_
  dsimp only [E]
  ring

/-- Statement — a step of the Lean proof of Lemma 5.38 [`lem:deleted-determinant-comparison`] (the paper's
proof uses Fourier summation on the shifted grid instead). For a compact density set, fixed
shape bound and tuning constants, the cubic far-cell error retains the
tuning scale. The constant and temperature threshold precede the torus,
twist, center and tuned output. -/
theorem hmsosTunedLogRatioFarStencil : HmsosTunedLogRatioFarStencil := by
  intro Q hQ H C₀ c₀ C₁ hC₀ hc₀ hC₁
  obtain ⟨c, hc, hlower⟩ := nativeFreeSymbol_uniform_lower Q hQ
  obtain ⟨A, hA, hfree⟩ := nativeFreeSymbol_uniform_angularJets
  let c' := min c (1 / (1 + Real.pi))
  let B := 1 + C₁ + C₁ / c
  let S := 4 * max 1 H * Real.pi
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBc : C₁ / c ≤ B := by dsimp only [B]; linarith
  have hBC : C₁ ≤ B := by dsimp only [B]; linarith [div_pos hC₁ hc]
  have hc' : 0 < c' := lt_min hc (by positivity)
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨320 * B * (A * S / c') ^ 3, by positivity, ?_⟩
  have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  have hexp := Real.tendsto_exp_atBot.comp
    (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
  have hlim : Tendsto (fun β : ℝ => B * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa [coefficientRgMovingScale] using (hexp.const_mul C₀).const_mul B
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with β hβ
  intro F hb ξ hξ MP ρ w P hρ ht T hT θ z hz
  let σ := openDensitySimplexReverse ρ
  let d := freeSectorNodeDistance σ z
  let r := c' * d / 2
  let R := freeSectorFarRadius T H
  let δ := coefficientRgMovingScale C₀ c₀ β
  let ε := B * δ
  change S < (T.scale : ℝ) * d → _
  intro hfar imaginary
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have hε : 0 ≤ ε := mul_nonneg hB.le hδ
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hD : 2 * R < d := by
    rw [show 2 * R = S / (T.scale : ℝ) by dsimp only [R, S, freeSectorFarRadius]; ring,
      div_lt_iff₀ hn, mul_comm]
    exact hfar
  have hd : 0 < d := by linarith [freeSectorFarRadius_pos T H]
  have hr : 0 < r := by positivity
  have hdπ : d ≤ Real.pi := by
    refine (min_le_left _ _).trans ?_
    exact norm_prod_le_iff.mpr ⟨Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _⟩
  have hr' : r ≤ 1 := by
    have hc'π : c' ≤ 1 / (1 + Real.pi) := min_le_right _ _
    have hmul := mul_le_mul hc'π hdπ hd.le (by positivity : 0 ≤ 1 / (1 + Real.pi))
    have hπ : Real.pi / (1 + Real.pi) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [div_mul_eq_mul_div, one_mul] at hmul
    dsimp only [r]
    linarith
  have hz' : z ∈ freeSectorCharacterGrid T θ \ freeSectorNearGrid T σ θ H :=
    Finset.mem_sdiff.mpr ⟨hz, fun hzU => (not_le_of_gt hD) (freeSectorNearGrid_iff_radius.mp hzU).2⟩
  have hlow (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) :
      r ≤ ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) (freeSectorPrincipalAngles z + v)‖ := by
    have hh := nativeFreeSymbol_lower_angular hc.le hlower hρ (freeSectorPrincipalAngles z + v)
    rw [freeSectorMomentumPoint_add, freeSectorMomentumPoint_principalAngles] at hh
    have hdist := freeSectorNodeDistance_lower_far hz' v hv
    have hnonneg : 0 ≤ d / 2 := by positivity
    calc
      r = c' * (d / 2) := by dsimp only [r]; ring
      _ ≤ c * (d / 2) := mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdist hc.le).trans hh
  have hsmooth : ContDiff ℝ 3 (physicalDressedDispersion P) := by
    obtain ⟨D, _, he, _⟩ := ht.1
    rw [← funext he]
    exact D.shell.D_gevreyTwo.1.of_le (by simp)
  have hclose (k : ℝ × ℝ) := tunedDispersion_retains_angularBounds ht hc hC₀ hC₁ hlower hρ k
  have hrel (k : ℝ × ℝ) : ‖physicalDressedDispersion P k -
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ ≤
        ε * ‖kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ :=
    (hclose k).1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBc hδ) (norm_nonneg _))
  have hdiff (k : ℝ × ℝ) (j : ℕ) (hj : j ≤ 3) :
      CoefficientRgDressedDispersionC3Deviation P ρ j k ≤ ε :=
    ((hclose k).2 j hj).trans (mul_le_mul_of_nonneg_right hBC hδ)
  have h := tunedGridLogPart_far_stencil ρ P T H hT z imaginary hA hε hβ.le hr hr'
    hlow hsmooth hrel (hfree _) hdiff
  refine h.trans_eq ?_
  have he : A * R / r = (A * S / c') * ((T.scale : ℝ) * d)⁻¹ := by
    dsimp only [R, r, S, freeSectorFarRadius]
    field_simp [hn.ne', hd.ne', hc'.ne']
    ring
  rw [he, mul_pow]
  dsimp only [ε]
  ring

private theorem tunedDeterminantCorrection_norm_le (ρ : OpenDensitySimplex)
    (P : PhysicalDispersionSetup) {e : ℝ} (he : ∀ z, ‖hmsosTunedGridLogRatio ρ P z‖ ≤ e) :
    ‖hmsosTunedDeterminantCorrection ρ P‖ ≤ e := by
  let μ := (volume.prod volume).restrict momentumSquare
  let u := hmsosTunedGridLogRatio ρ P ∘ freeSectorMomentumPoint
  have hfinite : IsFiniteMeasure μ := by
    dsimp only [μ, momentumSquare]
    rw [← Measure.prod_restrict]
    infer_instance
  have hvolume : μ.real univ = (2 * Real.pi) ^ 2 := by
    dsimp only [μ]
    rw [measureReal_def, Measure.restrict_apply_univ]
    simp only [momentumSquare, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi),
      ENNReal.toReal_ofReal (by positivity), pow_two]
  have heq : hmsosTunedDeterminantCorrection ρ P =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ k, u k ∂μ := by
    rw [hmsosTunedDeterminantCorrection]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun k =>
      (hmsosTunedGridLogRatio_momentumPoint ρ P k).symm)
  rw [heq, norm_mul, norm_inv, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ ((2 * Real.pi) ^ 2)⁻¹ * (e * μ.real univ) := mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le_const (Eventually.of_forall fun k => he (freeSectorMomentumPoint k)))
      (by positivity)
    _ = e := by rw [hvolume, mul_comm e, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 2 ≠ 0), one_mul]

private theorem tunedGridLogCorrection_components (ρ : OpenDensitySimplex)
    (P : PhysicalDispersionSetup) (hcont : Continuous (physicalDressedDispersion P)) {e : ℝ}
    (he : ∀ z, ‖hmsosTunedGridLogRatio ρ P z‖ ≤ e) :
    ∀ imaginary : Bool,
      let f := hmsosTunedGridLogPart ρ P imaginary
      Measurable f ∧ Integrable (f ∘ freeSectorAngularPoint) freeSectorAngularVolume ∧
        freeSectorOffsetMean (f ∘ freeSectorMomentumPoint) =
          if imaginary then (hmsosTunedDeterminantCorrection ρ P).im
          else (hmsosTunedDeterminantCorrection ρ P).re := by
  let u := hmsosTunedGridLogRatio ρ P
  let v := u ∘ freeSectorMomentumPoint
  let μ := ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare
  have hu : Measurable u := hmsosTunedGridLogRatio_measurable ρ P hcont
  have hfin : IsFiniteMeasure μ := by
    dsimp only [μ, freeSectorPrincipalSquare]
    rw [← Measure.prod_restrict]
    infer_instance
  have hv : Integrable v μ := (integrable_const (μ := μ) e).mono'
    (hu.comp (by fun_prop [freeSectorMomentumPoint])).aestronglyMeasurable
    (Eventually.of_forall fun k => he (freeSectorMomentumPoint k))
  have hrestrict : μ = (volume.prod volume).restrict momentumSquare := by
    unfold μ freeSectorPrincipalSquare momentumSquare
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hc : hmsosTunedDeterminantCorrection ρ P =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * (∫ k, v k ∂μ) := by
    rw [hmsosTunedDeterminantCorrection, ← hrestrict, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun k =>
      (hmsosTunedGridLogRatio_momentumPoint ρ P k).symm)
  intro imaginary
  let f := hmsosTunedGridLogPart ρ P imaginary
  have hf : Measurable f := by
    cases imaginary
    · exact Complex.measurable_re.comp hu
    · exact Complex.measurable_im.comp hu
  have hi : Integrable (f ∘ freeSectorMomentumPoint) μ := by
    cases imaginary
    · exact hv.re
    · exact hv.im
  refine ⟨hf, (freeSector_integrable_angular_iff hf).mpr hi, ?_⟩
  cases imaginary
  · change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, (v k).re ∂μ) = (hmsosTunedDeterminantCorrection ρ P).re
    rw [hc, Complex.re_ofReal_mul]
    exact congrArg (((2 * Real.pi) ^ 2)⁻¹ * ·) (integral_re hv)
  · change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, (v k).im ∂μ) = (hmsosTunedDeterminantCorrection ρ P).im
    rw [hc, Complex.im_ofReal_mul]
    exact congrArg (((2 * Real.pi) ^ 2)⁻¹ * ·) (integral_im hv)

private theorem tunedGridLogSum_norm_le_of_stencil (ρ : OpenDensitySimplex)
    (P : PhysicalDispersionSetup) (hcont : Continuous (physicalDressedDispersion P))
    (H : ℝ) (T : RGTorusShape) (hshape : rgTorusShapeNorm T ≤ H)
    (θ : Circle × Circle) {e B : ℝ} (he : ∀ z, ‖hmsosTunedGridLogRatio ρ P z‖ ≤ e) (hB : 0 ≤ B)
    (hfar : ∀ z ∈ freeSectorCharacterGrid T θ,
      let d := (T.scale : ℝ) * freeSectorNodeDistance (openDensitySimplexReverse ρ) z
      4 * max 1 H * Real.pi < d → ∀ imaginary : Bool,
        let f := hmsosTunedGridLogPart ρ P imaginary ∘ freeSectorReciprocalCellPoint T z
        |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤ B * d⁻¹ ^ 3) :
    let R := 4 * max 1 H * Real.pi
    let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
    ‖(∑ z ∈ freeSectorCharacterGrid T θ, hmsosTunedGridLogRatio ρ P z) -
      (freeSectorVolume T : ℂ) * hmsosTunedDeterminantCorrection ρ P‖ ≤
        2 * (A * R ^ 2 * (2 * e) + B * (9 * A / R)) := by
  let R := 4 * max 1 H * Real.pi
  let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
  let E := A * R ^ 2 * (2 * e) + B * (9 * A / R)
  let G := freeSectorCharacterGrid T θ
  let s := (∑ z ∈ G, hmsosTunedGridLogRatio ρ P z) -
    (freeSectorVolume T : ℂ) * hmsosTunedDeterminantCorrection ρ P
  have hR : 1 ≤ R := by
    have hm : 1 ≤ max 1 H := le_max_left _ _
    dsimp only [R]
    nlinarith only [Real.pi_gt_three, hm, mul_nonneg (sub_nonneg.mpr hm) Real.pi_pos.le]
  have hE (imaginary : Bool) :
      |if imaginary then s.im else s.re| ≤ E := by
    let f := hmsosTunedGridLogPart ρ P imaginary
    obtain ⟨hf, hi, hc⟩ := tunedGridLogCorrection_components ρ P hcont he imaginary
    have h := freeSector_centeredGridSum_le_of_cell_bounds H T hshape θ
      (openDensitySimplexReverse ρ) f (R := R) (e := 2 * e) hR
      (mul_nonneg (by norm_num) ((norm_nonneg _).trans (he 1))) hB
      (fun z _ _ => hmsosTunedGridLogPart_stencil_le_of_uniform_bound ρ P he T z imaginary)
      (fun z hz hfar' => hfar z hz hfar' imaginary)
    rw [freeSector_centeredGridSum_eq T θ f hf hi, hc] at h
    cases imaginary
    · simpa only [s, G, f, hmsosTunedGridLogPart, Bool.false_eq_true, ite_false,
        Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum] using h
    · simpa only [s, G, f, hmsosTunedGridLogPart, ite_true,
        Complex.sub_im, Complex.im_ofReal_mul, Complex.im_sum] using h
  exact (Complex.norm_le_abs_re_add_abs_im s).trans
    ((add_le_add (hE false) (hE true)).trans_eq (by ring))

/-- Statement — the full and deleted products of the same-zero
determinant lemma (Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). The compact density
set, shape bound, and tuning constants precede the uniform remainder
constant and temperature threshold. The correction bound and pressure identity
precede the product estimates. The estimate covers every admitted
torus, the full twisted Fourier grid and any such grid
with at most two points deleted, including the two retained modes. -/
theorem hmsosTunedSameZeroDeterminants
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (H : ℝ)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
        {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P →
        ‖hmsosTunedDeterminantCorrection ρ P‖ ≤ C * coefficientRgMovingScale C₀ c₀ β ∧
        hmsosTunedDressedPressure P =
          (freeSectorPressure (openDensitySimplexReverse ρ) +
            Real.log (coefficientRgOrientedFreeWeights ρ).a) +
          (hmsosTunedDeterminantCorrection ρ P).re ∧
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
          ∀ (θ : Circle × Circle) (S : Finset (Circle × Circle)),
            S ⊆ freeSectorCharacterGrid T θ → (freeSectorCharacterGrid T θ \ S).card ≤ 2 →
            ∃ η : ℂ, ‖η‖ ≤ C * coefficientRgMovingScale C₀ c₀ β ∧
              (∏ z ∈ S, physicalDressedDispersion P (freeSectorPrincipalAngles z)) =
                Complex.exp ((freeSectorVolume T : ℂ) * hmsosTunedDeterminantCorrection ρ P + η) *
                  ∏ z ∈ S, kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) (freeSectorPrincipalAngles z) := by
  obtain ⟨U, hU, hu⟩ := hmsosTunedGridLogRatio_uniform_bound Q hQ hC₀ hc₀ hC₁
  obtain ⟨B, hB, hf⟩ := hmsosTunedLogRatioFarStencil Q hQ H C₀ c₀ C₁ hC₀ hc₀ hC₁
  let R := 4 * max 1 H * Real.pi
  let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
  let C := 2 * (A * R ^ 2 * (2 * U) + B * (9 * A / R)) + 2 * U
  refine ⟨C, by dsimp only [C, A, R]; positivity, ?_⟩
  filter_upwards [hu, hf] with β hUβ hFβ
  intro F hb ξ hξ MP ρ w P hρ ht
  let δ := coefficientRgMovingScale C₀ c₀ β
  let u := hmsosTunedGridLogRatio ρ P
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have hu : ∀ z, ‖u z‖ ≤ U * δ := hUβ hρ ht
  have hUC : U ≤ C := by
    have hp : 0 ≤ 2 * (A * R ^ 2 * (2 * U) + B * (9 * A / R)) := by dsimp only [A, R]; positivity
    dsimp only [C]
    linarith only [hp, hU]
  refine ⟨(tunedDeterminantCorrection_norm_le ρ P hu).trans
    (mul_le_mul_of_nonneg_right hUC hδ), hmsosTunedDressedPressure_eq_free_add_correction ht, ?_⟩
  intro T hshape θ S hS hcard
  let G := freeSectorCharacterGrid T θ
  let c := (freeSectorVolume T : ℂ) * hmsosTunedDeterminantCorrection ρ P
  have hcont : Continuous (physicalDressedDispersion P) := by
    obtain ⟨D, _, hD, _⟩ := ht.1
    rw [← funext hD]
    exact D.shell.D_gevreyTwo.1.continuous
  have hsum := tunedGridLogSum_norm_le_of_stencil ρ P hcont H T hshape θ hu (mul_nonneg hB hδ)
    (hFβ hρ ht T hshape θ)
  have hdiff : ‖∑ z ∈ G \ S, u z‖ ≤ 2 * (U * δ) := calc
    _ ≤ ∑ z ∈ G \ S, ‖u z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ G \ S, U * δ := Finset.sum_le_sum fun z _ => hu z
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hU.le hδ)
  let η := (∑ z ∈ S, u z) - c
  refine ⟨η, ?_, ?_⟩
  · have heq : η = ((∑ z ∈ G, u z) - c) - (∑ z ∈ G \ S, u z) := by
      rw [← Finset.sum_sdiff hS (f := u)]
      dsimp only [η]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add hsum hdiff).trans_eq (by dsimp only [A, R, C]; ring))
  · rw [hmsosTunedGridProduct_eq_exp_sum ht, show c + η = ∑ z ∈ S, u z by
      dsimp only [η]; abel]

end

end TiltedIsing.Impl.Transfer

end
