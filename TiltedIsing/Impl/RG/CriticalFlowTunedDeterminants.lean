-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
public import TiltedIsing.Impl.Transfer.HmsosSameZeroDeterminants
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import all TiltedIsing.Impl.Transfer.HmsosSameZeroDeterminants
import all TiltedIsing.Impl.Transfer.HmsosTunedCharacterComparison
import Mathlib.Tactic

/-! # Same-zero determinant estimates for the native matching chart

The determinant proof uses the physical symbol, its two zeros, and its
three-jet deviation. The post-correction native chart supplies the same
physical symbol at a halved cutoff. This module applies the estimates of
`HmsosSameZeroDeterminants` and `HmsosTunedCharacterComparison` to the
data their proofs use, with the original finite-cell stencil and normalization.
-/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Filter Lozenge MeasureTheory RG Set Topology UnitAddTorus
open scoped BigOperators Classical ContDiff

noncomputable section

/-- Analytic data used by the same-zero determinant comparison
(Proposition 5.40 [`prop:fixed-zero-tuning`] and the same-zero product estimate). -/
structure PhysicalPacketFiveTunedDispersionAt (ρ : OpenDensitySimplex)
    (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup) (budget : ℝ) : Prop where
  chart : ∃ D : AdaptedInfraredCutoffData, ∀ k, D.shell.D k = physicalDressedDispersion P k
  zeros : ∀ k ∈ momentumSquare, physicalDressedDispersion P k = 0 ↔
    k = coefficientRgOrientedFermiMomentum ρ ∨ k = -coefficientRgOrientedFermiMomentum ρ
  deviation : ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
    coefficientRgLiquidWeightRatioDistance w ρ +
      CoefficientRgDressedDispersionC3Deviation P ρ j k ≤ budget

private theorem packetFive_dispersionSub_norm_le_distance
    {β : ℝ} {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (ht : PhysicalPacketFiveTunedDispersionAt ρ w P
      (C₁ * coefficientRgMovingScale C₀ c₀ β))
    {k : ℝ × ℝ} (hk : k ∈ momentumSquare) :
    ‖physicalDressedDispersion P k - kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) k‖ ≤
      (C₁ * coefficientRgMovingScale C₀ c₀ β) *
        freeZeroDistance (openDensitySimplexReverse ρ) k := by
  let d := C₁ * coefficientRgMovingScale C₀ c₀ β
  let p := coefficientRgOrientedFermiMomentum ρ
  let g := kasteleynSymbol (coefficientRgOrientedFreeWeights ρ)
  let h := fun q => physicalDressedDispersion P q - g q
  obtain ⟨D, hD⟩ := ht.chart
  have hdif : Differentiable ℝ h := by
    have hdisp : physicalDressedDispersion P = D.shell.D := (funext hD).symm
    dsimp only [h]
    rw [hdisp]
    apply (D.shell.D_gevreyTwo.1.differentiable (by simp)).sub
    dsimp only [g, kasteleynSymbol]
    fun_prop [kasteleynSymbol]
  have hbnd (q : ℝ × ℝ) (hq : q ∈ momentumSquare) : ‖fderiv ℝ h q‖ ≤ d := by
    have hnonneg : 0 ≤ coefficientRgLiquidWeightRatioDistance w ρ := norm_nonneg _
    have hh := (le_add_of_nonneg_left hnonneg).trans (ht.deviation 1 (by decide) q hq)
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
      (((ht.zeros q hq).mpr hzero).trans (((coefficientRgOrientedFreeSymbol_zero_iff ρ q hq).mpr hzero).symm))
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
private theorem packetFive_gridLogRatio_uniform_bound (Q : Set OpenDensitySimplex) (hQ : IsCompact Q)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → PhysicalPacketFiveTunedDispersionAt ρ w P (C₁ * coefficientRgMovingScale C₀ c₀ β) →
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
  intro ρ w P hρ ht z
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
        packetFive_dispersionSub_norm_le_distance ht (principalAngles_mem_momentumSquare z)
      _ = (B * δ) * (c * freeZeroDistance (openDensitySimplexReverse ρ) k) := by
        dsimp only [B]
        field_simp [hc.ne']
      _ ≤ (B * δ) * ‖μ‖ := mul_le_mul_of_nonneg_left
        (hlower ρ hρ k (principalAngles_mem_momentumSquare z)) (mul_nonneg hB.le hδ)
  rw [hadd, mul_assoc]
  exact (Complex.norm_log_one_add_half_le_self (hratio.trans hβ.le)).trans
    (mul_le_mul_of_nonneg_left hratio (by norm_num))

/-- The finite-product identity of the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`] before estimating the
logarithmic sum. The finite set can be the full grid or the grid with the
retained modes deleted. A common zero gives a zero factor on each side. -/
private theorem packetFive_gridProduct_eq_exp_sum
    {β : ℝ} {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (ht : PhysicalPacketFiveTunedDispersionAt ρ w P
      (C₁ * coefficientRgMovingScale C₀ c₀ β))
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
  have hsame : D = 0 ↔ μ = 0 := (ht.zeros k (principalAngles_mem_momentumSquare z)).trans
    (coefficientRgOrientedFreeSymbol_zero_iff ρ k (principalAngles_mem_momentumSquare z)).symm
  change D = Complex.exp (if μ = 0 then 0 else Complex.log (D / μ)) * μ
  by_cases hμ : μ = 0
  · rw [hμ, mul_zero]
    exact hsame.mpr hμ
  rw [ite_eq_right hμ, Complex.exp_log (div_ne_zero (mt hsame.mp hμ) hμ), div_mul_cancel₀ _ hμ]

private theorem packetFive_dispersion_retains_angularBounds
    {β : ℝ} {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (ht : PhysicalPacketFiveTunedDispersionAt ρ w P
      (C₁ * coefficientRgMovingScale C₀ c₀ β))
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
        packetFive_dispersionSub_norm_le_distance ht hq
      _ = (C₁ / c * δ) * (c * freeZeroDistance (openDensitySimplexReverse ρ) q) := by
        field_simp [hc.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlower ρ hρ q hq) (by
        dsimp only [δ, coefficientRgMovingScale]
        positivity)
  · intro j hj
    rw [tunedAngularJet_congr hperiod j (freeSectorMomentumPoint_principalAngles z).symm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (ht.deviation j hj q hq)

private theorem packetFive_gridLogRatio_farStencil :
  ∀ (Q : Set OpenDensitySimplex), IsCompact Q → ∀ (H C₀ c₀ C₁ : ℝ),
    0 < C₀ → 0 < c₀ → 0 < C₁ → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → PhysicalPacketFiveTunedDispersionAt ρ w P (C₁ * coefficientRgMovingScale C₀ c₀ β) →
        ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
          ∀ (θ z : Circle × Circle), z ∈ freeSectorCharacterGrid T θ →
            let d := (T.scale : ℝ) * freeSectorNodeDistance (openDensitySimplexReverse ρ) z
            4 * max 1 H * Real.pi < d → ∀ imaginary : Bool,
              let f := hmsosTunedGridLogPart ρ P imaginary ∘ freeSectorReciprocalCellPoint T z
              |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤
                (B * coefficientRgMovingScale C₀ c₀ β) * d⁻¹ ^ 3 := by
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
  intro ρ w P hρ ht T hT θ z hz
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
    obtain ⟨D, he⟩ := ht.chart
    rw [← funext he]
    exact D.shell.D_gevreyTwo.1.of_le (by simp)
  have hclose (k : ℝ × ℝ) := packetFive_dispersion_retains_angularBounds ht hc hC₀ hC₁ hlower hρ k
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

/-- The pressure comparison needs only the common zeros and the chart’s log integrability. -/
theorem packetFive_dressedPressure_eq_free_add_correction
    {β : ℝ} {ρ : OpenDensitySimplex} {C₀ c₀ C₁ : ℝ} {w : LiquidHoneycombWeights}
    {P : PhysicalDispersionSetup} (h : PhysicalPacketFiveTunedDispersionAt ρ w P
      (C₁ * coefficientRgMovingScale C₀ c₀ β)) :
    hmsosTunedDressedPressure P =
      (freeSectorPressure (openDensitySimplexReverse ρ) +
        Real.log (coefficientRgOrientedFreeWeights ρ).a) +
      (hmsosTunedDeterminantCorrection ρ P).re := by
  obtain ⟨D, hD⟩ := h.chart
  let μ := (volume.prod volume).restrict momentumSquare
  let w₀ := coefficientRgOrientedFreeWeights ρ
  let f := physicalDressedDispersion P
  let g := kasteleynSymbol w₀
  let u (k : ℝ × ℝ) := if g k = 0 then 0 else Complex.log (f k / g k)
  have hfinite : IsFiniteMeasure μ := by
    dsimp [μ, momentumSquare]
    rw [← Measure.prod_restrict]
    infer_instance
  have hf : Integrable (fun k => Real.log ‖f k‖) μ := by
    have hlog := tunedShellLog_integrable (D := D) (p := coefficientRgOrientedFermiMomentum ρ)
      (fun k hk => hD k ▸ h.zeros k hk)
    simpa only [hD, f, IntegrableOn, μ] using hlog
  have hg : Integrable (fun k => Real.log ‖g k‖) μ :=
    kasteleynLogNorm_integrableOn_momentumSquare w₀
  have heq : (fun k => Real.log ‖f k‖ - Real.log ‖g k‖) =ᵐ[μ] fun k => (u k).re := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc),
      Dimers.kasteleynSymbol_ne_zero_ae_on_square w₀] with k hk hg₀
    have hf₀ : f k ≠ 0 := fun h₀ => hg₀ ((coefficientRgOrientedFreeSymbol_zero_iff ρ k hk).mpr
      ((h.zeros k hk).mp h₀))
    change _ = (if g k = 0 then 0 else Complex.log (f k / g k)).re
    rw [ite_eq_right hg₀, Complex.log_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hf₀) (norm_ne_zero_iff.mpr hg₀)]
  have hu : Integrable u μ := by
    have hmeasF : Measurable f := by
      rw [show f = D.shell.D from (funext hD).symm]
      exact D.shell.D_gevreyTwo.1.continuous.measurable
    have hmeasG : Measurable g := by
      dsimp only [g]
      fun_prop [kasteleynSymbol]
    have hmeas : Measurable u := by
      classical
      exact Measurable.ite (p := fun k => g k = 0)
        (hmeasG (measurableSet_singleton (0 : ℂ))) measurable_const
        (Complex.measurable_log.comp (hmeasF.div hmeasG))
    refine Integrable.re_im_iff.mp ⟨(hf.sub hg).congr heq, ?_⟩
    refine (integrable_const (μ := μ) Real.pi).mono' (Complex.measurable_im.comp hmeas).aestronglyMeasurable
      (Eventually.of_forall fun k => ?_)
    by_cases hk : g k = 0
    · simp [u, hk, Real.pi_pos.le]
    · simpa [u, hk, Complex.log_im, Real.norm_eq_abs] using Complex.abs_arg_le_pi (f k / g k)
  have hre : (∫ k, u k ∂μ).re = (∫ k, Real.log ‖f k‖ ∂μ) -
      ∫ k, Real.log ‖g k‖ ∂μ := by
    calc
      (∫ k, u k ∂μ).re = ∫ k, (u k).re ∂μ := (integral_re hu).symm
      _ = ∫ k, (Real.log ‖f k‖ - Real.log ‖g k‖) ∂μ := integral_congr_ae heq.symm
      _ = _ := integral_sub hf hg
  have hcorr : (hmsosTunedDeterminantCorrection ρ P).re =
      ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, u k ∂μ).re := by
    change (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * (∫ k, u k ∂μ)).re = _
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hcorr, hre, ← nativeFreePressure_eq]
  change ((2 * Real.pi) ^ 2)⁻¹ * (∫ k, Real.log ‖f k‖ ∂μ) = _
  ring

/-- Statement — the full and deleted products of the same-zero
determinant lemma (Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). The compact density
set, shape bound, and tuning constants precede the uniform remainder
constant and temperature threshold. The correction bound and pressure identity
precede the product estimates. The estimate covers every admitted
torus, the full twisted Fourier grid and any such grid
with at most two points deleted, including the two retained modes. -/
theorem physicalPacketFive_sameZeroDeterminants_of_tunedDispersion
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (H : ℝ)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      ∀ {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → PhysicalPacketFiveTunedDispersionAt ρ w P (C₁ * coefficientRgMovingScale C₀ c₀ β) →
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
  obtain ⟨U, hU, hu⟩ := packetFive_gridLogRatio_uniform_bound Q hQ hC₀ hc₀ hC₁
  obtain ⟨B, hB, hf⟩ := packetFive_gridLogRatio_farStencil Q hQ H C₀ c₀ C₁ hC₀ hc₀ hC₁
  let R := 4 * max 1 H * Real.pi
  let A := 2 * (2 * max 1 H / Real.pi + 4) ^ 2
  let C := 2 * (A * R ^ 2 * (2 * U) + B * (9 * A / R)) + 2 * U
  refine ⟨C, by dsimp only [C, A, R]; positivity, ?_⟩
  filter_upwards [hu, hf] with β hUβ hFβ
  intro ρ w P hρ ht
  let δ := coefficientRgMovingScale C₀ c₀ β
  let u := hmsosTunedGridLogRatio ρ P
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have hu : ∀ z, ‖u z‖ ≤ U * δ := hUβ hρ ht
  have hUC : U ≤ C := by
    have hp : 0 ≤ 2 * (A * R ^ 2 * (2 * U) + B * (9 * A / R)) := by dsimp only [A, R]; positivity
    dsimp only [C]
    linarith only [hp, hU]
  refine ⟨(tunedDeterminantCorrection_norm_le ρ P hu).trans
    (mul_le_mul_of_nonneg_right hUC hδ), packetFive_dressedPressure_eq_free_add_correction ht, ?_⟩
  intro T hshape θ S hS hcard
  let G := freeSectorCharacterGrid T θ
  let c := (freeSectorVolume T : ℂ) * hmsosTunedDeterminantCorrection ρ P
  have hcont : Continuous (physicalDressedDispersion P) := by
    obtain ⟨D, hD⟩ := ht.chart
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
  · rw [packetFive_gridProduct_eq_exp_sum ht, show c + η = ∑ z ∈ S, u z by
      dsimp only [η]; abel]

/-- Statement — the proof of Proposition 5.42 [`prop:interacting-central-sector`]. The compact density set, torus
shape bound and tuning constants precede the constants and size threshold.
After the zero-source last-mode estimate at the tuned dispersion, the
same-zero product identity gives the free comparison in boundary-character
coordinates. The error is absolute at every twist. The same complex
bulk scalar appears on both sides of the comparison. -/
theorem physicalPacketFive_tunedCharacterComparison_of_lastMode
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (H L : ℝ) (hL : 0 ≤ L)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
        {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → PhysicalPacketFiveTunedDispersionAt ρ w P (C₁ * coefficientRgMovingScale C₀ c₀ β) →
        ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ (Δ : ℂ) (x : UnitAddTorus (Fin 2)),
          let G := freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
          let V := freeSectorVolume T
          let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
          let δ := coefficientRgMovingScale C₀ c₀ β
          let Z := hmsosTunedSignedCharacterPartition hb hξ hT w (fun _ => 1) x
          let bulk := Real.exp (V * (hmsosTunedDressedPressure P + Δ.re))
          let a := (coefficientRgOrientedFreeWeights ρ).a
          let cD := hmsosTunedDeterminantCorrection ρ P
          ‖Z - Complex.exp ((V : ℂ) * Δ) *
            (∏ z ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles z))‖ ≤ L * (δ + d) * bulk →
          ‖Z - Complex.exp ((V : ℂ) * (Δ + cD + (Real.log a : ℂ))) *
            hmsosTunedFreeCharacterDet ρ T x‖ ≤ C * (δ + d) * bulk := by
  obtain ⟨B, hB, N, hfree⟩ := tunedFreeDet_norm_le Q hQ H
  obtain ⟨D, hD, htuned⟩ := physicalPacketFive_sameZeroDeterminants_of_tunedDispersion Q hQ H hC₀ hc₀ hC₁
  have hdecay : Tendsto (fun β : ℝ => D * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
    have he := Real.tendsto_exp_atBot.comp
      (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
    simpa [coefficientRgMovingScale] using (he.const_mul C₀).const_mul D
  refine ⟨L + 2 * D * B, by positivity, N, ?_⟩
  filter_upwards [htuned, hdecay.eventually (gt_mem_nhds zero_lt_one)] with β htuned hsmall
  intro F hb ξ hξ ρ w P hρ ht T hT hN hshape Δ x G V d δ Z bulk a cD hlast
  obtain ⟨_, hpressure, hgrid⟩ := htuned hρ ht
  obtain ⟨η, hη, hid⟩ := hgrid T hshape (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
    G (by exact Finset.Subset.rfl) (by simp [G])
  rw [nativeFullGrid_eq_freeDet] at hid
  let s := Complex.exp ((V : ℂ) * (Δ + cD + (Real.log a : ℂ)))
  let f := hmsosTunedFreeCharacterDet ρ T x
  let p := freeSectorPressure (openDensitySimplexReverse ρ)
  have hrest : Complex.exp ((V : ℂ) * Δ) *
      (∏ z ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles z)) =
        Complex.exp η * (s * f) := by
    rw [hid]
    dsimp only [s, f, cD, V, a]
    simp only [Complex.exp_add, mul_add]
    ring
  have hs : ‖s‖ * Real.exp (V * p) = bulk := by
    dsimp only [s, bulk]
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re, hpressure]
    dsimp only [p, a, cD]
    ring
  have hsf : ‖s * f‖ ≤ B * bulk := by
    rw [norm_mul]
    calc
      _ ≤ ‖s‖ * (B * Real.exp (V * p)) :=
        mul_le_mul_of_nonneg_left (hfree T hN hshape ρ hρ x) (norm_nonneg _)
      _ = _ := by rw [mul_left_comm, hs]
  change ‖Z - s * f‖ ≤ _
  rw [hrest] at hlast
  have hη' : ‖η‖ ≤ 1 := hη.trans hsmall.le
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have herror : ‖Complex.exp η * (s * f) - s * f‖ ≤ (2 * D * B) * δ * bulk := by
    rw [← sub_one_mul, norm_mul]
    calc
      _ ≤ (2 * (D * δ)) * (B * bulk) :=
        mul_le_mul ((Complex.norm_exp_sub_one_le hη').trans
          (mul_le_mul_of_nonneg_left hη (by norm_num))) hsf (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ‖Z - Complex.exp η * (s * f)‖ + ‖Complex.exp η * (s * f) - s * f‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * (δ + d) * bulk + (2 * D * B) * δ * bulk := add_le_add hlast herror
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg
          (Nat.cast_nonneg _) _)) (by positivity)) (Real.exp_pos _).le)

end

end TiltedIsing.Impl.Transfer
