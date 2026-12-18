-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeSupport
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMomentInterpolation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Palm expectation of the localized height-square envelope

This is the Fubini and moment estimate used in the proof of Proposition 6.6 [`prop:physical-height-transfer`]. Its only variance premise is
`HmsosDiagonalHeightSecondMoment`, an expanded Lean form of the moment hypothesis of Proposition 6.6 (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

private theorem coordinateChangeCenteredHeight_jointMeasurable
    (L : StationaryErgodicLozengeLaw) :
    Measurable (fun p : DiagonalPoint × PlaneHoneycombMatching =>
      coordinateChangeCenteredHeight L p.2 p.1) := by
  change Measurable (Function.uncurry
    (fun t : DiagonalPoint => fun M : PlaneHoneycombMatching =>
      coordinateChangeCenteredHeight L M t))
  apply measurable_uncurry_of_continuous_of_measurable
  · intro M
    change Continuous (fun t : DiagonalPoint => coordinateChangeCenteredHeight L M t)
    unfold coordinateChangeCenteredHeight
    have hheight := diagonalLiftHeight_continuous_forVolume M
    exact (hheight.add (continuous_const.mul continuous_fst)).add
      (continuous_const.mul continuous_snd)
  · intro t
    unfold coordinateChangeCenteredHeight
    exact ((diagonalLiftHeight_measurable t).add measurable_const).add measurable_const

private theorem coordinateChangeHeight_lipschitz
    (M : PlaneHoneycombMatching) (t s : DiagonalPoint) :
    |diagonalLiftHeight M t - diagonalLiftHeight M s| ≤
      15 * periodDistance true t s := by
  have ht := (diagonalSurfacePoint_spec M t).1
  have hs := (diagonalSurfacePoint_spec M s).1
  have hl := steppedSurface_lipschitz (matchingSurface_monotone M) ht hs
  rw [(diagonalSurfacePoint_spec M t).2, (diagonalSurfacePoint_spec M s).2] at hl
  have hcoord : |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| ≤
      ∑ i : Fin 3, |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i| :=
    Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 3 => |diagonalSurfacePoint M t i - diagonalSurfacePoint M s i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ (2 : Fin 3))
  have hheight : |diagonalLiftHeight M t - diagonalLiftHeight M s| =
      |diagonalSurfacePoint M t 2 - diagonalSurfacePoint M s 2| := by
    simp [diagonalLiftHeight]
  rw [hheight]
  exact hcoord.trans hl

private theorem coordinateChangeCenteredHeight_bound_on_ball
    (L : StationaryErgodicLozengeLaw) (M : PlaneHoneycombMatching)
    (R : ℝ) (hR : 0 ≤ R) (t : DiagonalPoint)
    (ht : t ∈ Metric.closedBall (0 : DiagonalPoint) R) :
    |coordinateChangeCenteredHeight L M t| ≤ 32 * R := by
  letI : IsProbabilityMeasure L.measure := L.probability
  have hdistR : dist t (0 : DiagonalPoint) ≤ R := Metric.mem_closedBall.mp ht
  have hdist : dist t (0 : DiagonalPoint) = max |t.1| |t.2| := by
    rw [Prod.dist_eq]
    simp
  have ht₁ : |t.1| ≤ R := by
    rw [hdist] at hdistR
    exact le_trans (le_max_left _ _) hdistR
  have ht₂ : |t.2| ≤ R := by
    rw [hdist] at hdistR
    exact le_trans (le_max_right _ _) hdistR
  have hlen : coordinateLength t ≤ 2 * R := by
    unfold coordinateLength
    linarith
  have hheight := coordinateChangeHeight_lipschitz M t (0, 0)
  have hzero : diagonalLiftHeight M (0, 0) = 0 := by
    have h0 : matchingHeight M (0, 0) = 0 := matchingHeight_zero M
    simpa [diagonalPointOfHexCoord, h0] using diagonalLiftHeight_integer M (0, 0)
  rw [hzero, sub_zero] at hheight
  have hperiod : periodDistance true t (0, 0) ≤ coordinateLength t := by
    simpa [coordinateLength] using (periodDistance_comparison true t (0, 0)).2
  have hρ₀ : 0 ≤ lozengeOrientationDensity L 0 := measureReal_nonneg
  have hρ₁ : 0 ≤ lozengeOrientationDensity L 1 := measureReal_nonneg
  have hρ₀le : lozengeOrientationDensity L 0 ≤ 1 := by
    simpa [lozengeOrientationDensity] using
      (measureReal_le_one (μ := L.measure)
        (s := {M : PlaneHoneycombMatching | M.val (blackVertex 0) = 0}))
  have hρ₁le : lozengeOrientationDensity L 1 ≤ 1 := by
    simpa [lozengeOrientationDensity] using
      (measureReal_le_one (μ := L.measure)
        (s := {M : PlaneHoneycombMatching | M.val (blackVertex 0) = 1}))
  have hplane :
      |(coordinateChangeAlpha L).1 * t.1 + (coordinateChangeAlpha L).2 * t.2| ≤
        |t.1| + |t.2| := by
    have hα₁ : 0 ≤ (coordinateChangeAlpha L).1 := hρ₀
    have hα₂ : 0 ≤ (coordinateChangeAlpha L).2 := hρ₁
    calc
      _ ≤ |(coordinateChangeAlpha L).1 * t.1| +
          |(coordinateChangeAlpha L).2 * t.2| := abs_add_le _ _
      _ = (coordinateChangeAlpha L).1 * |t.1| +
          (coordinateChangeAlpha L).2 * |t.2| := by
        rw [abs_mul, abs_of_nonneg hα₁, abs_mul, abs_of_nonneg hα₂]
      _ ≤ |t.1| + |t.2| := by
        dsimp [coordinateChangeAlpha]
        nlinarith [mul_le_mul_of_nonneg_right hρ₀le (abs_nonneg t.1),
          mul_le_mul_of_nonneg_right hρ₁le (abs_nonneg t.2)]
  have hsum := abs_add_le (diagonalLiftHeight M t)
    ((coordinateChangeAlpha L).1 * t.1 + (coordinateChangeAlpha L).2 * t.2)
  calc
    |coordinateChangeCenteredHeight L M t| ≤
        |diagonalLiftHeight M t| +
          |(coordinateChangeAlpha L).1 * t.1 + (coordinateChangeAlpha L).2 * t.2| := by
      unfold coordinateChangeCenteredHeight
      simpa [add_assoc] using hsum
    _ ≤ 15 * periodDistance true t (0, 0) + coordinateLength t := by
      exact add_le_add hheight (hplane.trans (by simp [coordinateLength]))
    _ ≤ 32 * R := by nlinarith [hperiod, hlen]

theorem coordinateChangeCenteredHeight_sq_integrableOnFiniteProduct
    (L : StationaryErgodicLozengeLaw) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure PlaneHoneycombMatching) [IsFiniteMeasure ν] :
    Integrable (fun p : DiagonalPoint × PlaneHoneycombMatching =>
      |coordinateChangeCenteredHeight L p.2 p.1| ^ 2)
      ((volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)).prod
        ν) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  let μt := volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)
  have hfiniteT : μt Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : DiagonalPoint) R).measure_lt_top
  letI : IsFiniteMeasure μt := ⟨hfiniteT⟩
  letI : IsFiniteMeasure (μt.prod ν) := inferInstance
  have hmeas := coordinateChangeCenteredHeight_jointMeasurable L
  have hmeasSq : Measurable (fun p : DiagonalPoint × PlaneHoneycombMatching =>
        |coordinateChangeCenteredHeight L p.2 p.1| ^ 2) :=
    hmeas.abs.pow_const 2
  have hbound : ∀ p : DiagonalPoint × PlaneHoneycombMatching,
      p.1 ∈ Metric.closedBall (0 : DiagonalPoint) R →
        |coordinateChangeCenteredHeight L p.2 p.1| ^ 2 ≤ (32 * R) ^ 2 := by
    intro p hp
    have h := coordinateChangeCenteredHeight_bound_on_ball L p.2 R hR p.1 hp
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (by positivity : 0 ≤ 32 * R)
        (abs_nonneg (coordinateChangeCenteredHeight L p.2 p.1)))
    nlinarith
  have hballSet : ∀ᵐ p ∂(μt.prod ν),
      p ∈ Metric.closedBall (0 : DiagonalPoint) R ×ˢ Set.univ := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (s := Metric.closedBall (0 : DiagonalPoint) R ×ˢ Set.univ)
      (hs := measurableSet_closedBall.prod MeasurableSet.univ)]
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
    filter_upwards [] with M
    exact ⟨ht, Set.mem_univ M⟩
  have hball : ∀ᵐ p ∂(μt.prod ν),
      p.1 ∈ Metric.closedBall (0 : DiagonalPoint) R :=
    hballSet.mono (fun p hp => hp.1)
  apply Integrable.mono' (integrable_const ((32 * R) ^ 2)) hmeasSq.aestronglyMeasurable
  filter_upwards [hball] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hbound p hp

/-- Localized height-square energy. The ball is measured in the diagonal product metric, as in
the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`]. -/
noncomputable def coordinateChangeLocalizedHeightEnergy
    (L : StationaryErgodicLozengeLaw) (R : ℝ)
    (M : PlaneHoneycombMatching) : ℝ :=
  ∫ t in Metric.closedBall (0 : DiagonalPoint) R,
    coordinateChangeCenteredHeight L M t ^ 2 ∂volume

/-- The unnormalized horizontal-face Palm expectation of the localized square energy is bounded
by integrating over the ball the Palm square-root moment bound of `lem_diagonal_height_second_moment`.
The only variance input is `HmsosDiagonalHeightSecondMoment`, an expanded Lean form of the moment
hypothesis of Proposition 6.6 [`prop:physical-height-transfer`] (§6.1 [`sec:quantitative-coordinate-change`]). -/
theorem coordinateChangeLocalizedHeightEnergy_palm_expectation_bound
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ R : ℝ, 0 ≤ R →
        ∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂
            (L.measure.restrict coordinateChangePalmRootEvent) ≤
          ∫ t : DiagonalPoint,
            lozengeOrientationDensity L 2 * (4 * C') *
              Real.sqrt (1 + 2 * R) ∂
            (volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨C, C', hC, hC', hbase, hbaseSqrt, hPalm, hPalmSqrt⟩ :=
    lem_diagonal_height_second_moment L hvar
  refine ⟨C', hC', ?_⟩
  intro R hR
  let μt := volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)
  let μM := L.measure.restrict coordinateChangePalmRootEvent
  have hfiniteT : μt Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall (0 : DiagonalPoint) R).measure_lt_top
  letI : IsFiniteMeasure μt := ⟨hfiniteT⟩
  let f : DiagonalPoint × PlaneHoneycombMatching → ℝ := fun p =>
    |coordinateChangeCenteredHeight L p.2 p.1| ^ 2
  have hρ : 0 ≤ lozengeOrientationDensity L 2 := (L.density_positive 2).le
  have hprodPalm := coordinateChangeCenteredHeight_sq_integrableOnFiniteProduct
    L R hR μM
  have hproductPalm :
        (∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂μM) =
        ∫ p, f p ∂(μt.prod μM) := by
    calc
      _ = ∫ M, ∫ t, f (t, M) ∂μt ∂μM := by
        congr 1
        funext M
        simp [coordinateChangeLocalizedHeightEnergy, f, μt]
      _ = ∫ p, f p ∂(μt.prod μM) :=
        (integral_prod_symm f (by simpa [f] using hprodPalm)).symm
  have hiterPalmRight :
      (∫ p, f p ∂(μt.prod μM)) =
        ∫ t, ∫ M, f (t, M) ∂μM ∂μt :=
    integral_prod f (by simpa [f] using hprodPalm)
  have hpoint : ∀ t : DiagonalPoint,
      t ∈ Metric.closedBall (0 : DiagonalPoint) R →
      ∫ M, f (t, M) ∂μM ≤
        lozengeOrientationDensity L 2 * (4 * C') * Real.sqrt (1 + 2 * R) := by
    intro t ht
    have hsame : (fun M : PlaneHoneycombMatching => f (t, M)) =
        (fun M => |quantitativeCoordinateChangeG L M t| ^ 2) := by
      funext M
      simp [f, coordinateChangeCenteredHeight, quantitativeCoordinateChangeG,
        coordinateChangeAlpha]
    rw [hsame]
    change (∫ M in coordinateChangePalmRootEvent,
      |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure) ≤ _
    have hroot :
        (∫ M in coordinateChangePalmRootEvent,
          |quantitativeCoordinateChangeG L M t| ^ 2 ∂L.measure) =
          lozengeOrientationDensity L 2 *
            coordinateChangePalmGSecondMoment L t := by
      rw [coordinateChangePalmGSecondMoment]
      exact (div_mul_cancel₀ _ (ne_of_gt (L.density_positive 2))).symm.trans
        (mul_comm _ _)
    rw [hroot]
    have hdistR : dist t (0 : DiagonalPoint) ≤ R := Metric.mem_closedBall.mp ht
    have htcoord : coordinateLength t ≤ 2 * R := by
      rw [Prod.dist_eq] at hdistR
      have h₁' : dist t.1 0 ≤ R := (le_max_left _ _).trans hdistR
      have h₂' : dist t.2 0 ≤ R := (le_max_right _ _).trans hdistR
      have h₁ : |t.1| ≤ R := by simpa [Real.dist_eq] using h₁'
      have h₂ : |t.2| ≤ R := by simpa [Real.dist_eq] using h₂'
      unfold coordinateLength
      linarith
    have hsqrt : Real.sqrt (1 + coordinateLength t) ≤ Real.sqrt (1 + 2 * R) :=
      Real.sqrt_le_sqrt (by linarith)
    have hPalm' := hPalmSqrt t
    calc
      _ = lozengeOrientationDensity L 2 *
          coordinateChangePalmGSecondMoment L t := by rfl
      _ ≤ lozengeOrientationDensity L 2 * ((4 * C') * Real.sqrt (1 + 2 * R)) := by
        exact mul_le_mul_of_nonneg_left (hPalm'.trans
          (mul_le_mul_of_nonneg_left hsqrt (by positivity))) hρ
      _ = lozengeOrientationDensity L 2 * (4 * C') * Real.sqrt (1 + 2 * R) := by ring
  have hprodPalm' : Integrable f (μt.prod μM) := by
    simpa [f] using hprodPalm
  have hinnerIntegrable : Integrable (fun t => ∫ M, f (t, M) ∂μM) μt :=
    hprodPalm'.integral_prod_left
  have hconstIntegrable : Integrable
      (fun _ : DiagonalPoint =>
        lozengeOrientationDensity L 2 * (4 * C') * Real.sqrt (1 + 2 * R)) μt :=
    integrable_const _
  have hiterle :
      (∫ t, ∫ M, f (t, M) ∂μM ∂μt) ≤
        ∫ t : DiagonalPoint,
          lozengeOrientationDensity L 2 * (4 * C') * Real.sqrt (1 + 2 * R) ∂μt := by
    apply integral_mono_ae hinnerIntegrable hconstIntegrable
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
    exact hpoint t ht
  calc
    _ = ∫ p, f p ∂(μt.prod μM) := hproductPalm
    _ = ∫ t, ∫ M, f (t, M) ∂μM ∂μt := hiterPalmRight
    _ ≤ ∫ t : DiagonalPoint,
          lozengeOrientationDensity L 2 * (4 * C') * Real.sqrt (1 + 2 * R) ∂μt := hiterle

/-! ### HELPER Statement — Palm localized energy expectation

`coordinateChangeLocalizedHeightEnergy_palm_expectation_bound` states, verbatim:

```lean
theorem coordinateChangeLocalizedHeightEnergy_palm_expectation_bound
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ R : ℝ, 0 ≤ R →
        ∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂
            (L.measure.restrict coordinateChangePalmRootEvent) ≤
          ∫ t : DiagonalPoint,
            lozengeOrientationDensity L 2 * (4 * C') *
              Real.sqrt (1 + 2 * R) ∂
            (volume.restrict (Metric.closedBall (0 : DiagonalPoint) R))
```

- `L` and the source variance helper `hvar` are the law and only variance premise; the radius `R`
  is quantified after the common Palm moment constant is chosen.
- The expectation is the unnormalized horizontal-face restriction to `coordinateChangePalmRootEvent`.
- The pointwise Palm second-moment estimate gives the displayed square-root envelope over the
  ball. Fubini transfers it to the localized energy.
- This is the moment/Markov ingredient for the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

private theorem coordinateChangeDiagonalBall_volume_real_le (R : ℝ) (hR : 0 ≤ R) :
    (volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)).real Set.univ ≤
      4 * R ^ 2 := by
  have hball : Metric.closedBall (0 : DiagonalPoint) R =
      Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
    ext p
    simp [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, abs_le, max_le_iff]
    constructor
    · rintro ⟨⟨h₁l, h₁u⟩, h₂l, h₂u⟩
      exact ⟨Prod.mk_le_mk.mpr ⟨h₁l, h₂l⟩,
        Prod.mk_le_mk.mpr ⟨h₁u, h₂u⟩⟩
    · rintro ⟨hlo, hhi⟩
      have hlo' := Prod.mk_le_mk.mp hlo
      have hhi' := Prod.mk_le_mk.mp hhi
      exact ⟨⟨hlo'.1, hhi'.1⟩, hlo'.2, hhi'.2⟩
  rw [Measure.real, Measure.restrict_apply_univ]
  rw [hball, Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Icc, hR]
  nlinarith

/-- Markov's inequality for the localized square energy under the unnormalized horizontal-face
restriction. Its expectation is controlled by the conditional square-root height moment. -/
theorem coordinateChangeLocalizedHeightEnergy_markov
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ R ε : ℝ, 0 ≤ R → 0 < ε →
        (L.measure.restrict coordinateChangePalmRootEvent)
          {M | ε ≤ coordinateChangeLocalizedHeightEnergy L R M} ≤
        ENNReal.ofReal
          (lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
            Real.sqrt (1 + 2 * R) / ε) := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨C', hC', hEnergyAll⟩ :=
    coordinateChangeLocalizedHeightEnergy_palm_expectation_bound L hvar
  refine ⟨C', hC', ?_⟩
  intro R ε hR hε
  have hEnergy := hEnergyAll R hR
  let μt := volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)
  let μM := L.measure.restrict coordinateChangePalmRootEvent
  have hprod := coordinateChangeCenteredHeight_sq_integrableOnFiniteProduct
    L R hR μM
  have hprod' : Integrable
      (fun q : PlaneHoneycombMatching × DiagonalPoint =>
        coordinateChangeCenteredHeight L q.1 q.2 ^ 2) (μM.prod μt) := by
    simpa [Function.comp_def] using hprod.swap
  have henergy : Integrable (coordinateChangeLocalizedHeightEnergy L R) μM := by
    change Integrable
      (fun M => ∫ t, coordinateChangeCenteredHeight L M t ^ 2 ∂μt) μM
    exact hprod'.integral_prod_left
  have henergyNonneg : ∀ M, 0 ≤ coordinateChangeLocalizedHeightEnergy L R M := by
    intro M
    exact integral_nonneg (fun t => sq_nonneg _)
  have hscaled : Integrable
      (fun M => coordinateChangeLocalizedHeightEnergy L R M / ε) μM := by
    convert henergy.const_mul ε⁻¹ using 1 <;> ext M <;> simp [div_eq_mul_inv, mul_comm]
  have hscaledNonneg : 0 ≤ᵐ[μM]
      (fun M => coordinateChangeLocalizedHeightEnergy L R M / ε) := by
    filter_upwards [] with M
    exact div_nonneg (henergyNonneg M) hε.le
  have hset : ∀ M ∈ {M | ε ≤ coordinateChangeLocalizedHeightEnergy L R M},
      1 ≤ coordinateChangeLocalizedHeightEnergy L R M / ε := by
    intro M hM
    exact (le_div_iff₀ hε).2 (by simpa using hM)
  have hmarkov := hscaled.measure_le_integral hscaledNonneg hset
  have hintegralScaled :
      (∫ M, coordinateChangeLocalizedHeightEnergy L R M / ε ∂μM) =
        (∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂μM) / ε := by
    calc
      _ = ∫ M, ε⁻¹ * coordinateChangeLocalizedHeightEnergy L R M ∂μM := by
        congr 1
        funext M
        simp [div_eq_mul_inv, mul_comm]
      _ = ε⁻¹ * ∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂μM :=
        integral_const_mul _ _
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hvol := coordinateChangeDiagonalBall_volume_real_le R hR
  let c : ℝ := lozengeOrientationDensity L 2 * (4 * C') * Real.sqrt (1 + 2 * R)
  have hρ : 0 ≤ lozengeOrientationDensity L 2 := (L.density_positive 2).le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hconstant :
      (∫ t : DiagonalPoint, c ∂μt) = c * μt.real Set.univ := by
    rw [integral_const, smul_eq_mul]
    exact mul_comm _ _
  have hconstantBound :
      (∫ t : DiagonalPoint, c ∂μt) ≤
        lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
          Real.sqrt (1 + 2 * R) := by
    calc
      _ = c * μt.real Set.univ := hconstant
      _ ≤ c * (4 * R ^ 2) := mul_le_mul_of_nonneg_left hvol hc
      _ = lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
          Real.sqrt (1 + 2 * R) := by dsimp [c]; ring
  have hbound :
      (∫ M, coordinateChangeLocalizedHeightEnergy L R M ∂μM) / ε ≤
        (lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
          Real.sqrt (1 + 2 * R)) / ε := by
    apply div_le_div_of_nonneg_right _ hε.le
    exact hEnergy.trans (by simpa [c, μt] using hconstantBound)
  calc
    μM {M | ε ≤ coordinateChangeLocalizedHeightEnergy L R M} ≤
        ENNReal.ofReal
          (∫ M, coordinateChangeLocalizedHeightEnergy L R M / ε ∂μM) := hmarkov
    _ ≤ ENNReal.ofReal
          (lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
            Real.sqrt (1 + 2 * R) / ε) := by
      apply ENNReal.ofReal_le_ofReal
      rw [hintegralScaled]
      exact hbound

/-! ### HELPER Statement — Markov bound for localized energy

`coordinateChangeLocalizedHeightEnergy_markov` states, verbatim:

```lean
theorem coordinateChangeLocalizedHeightEnergy_markov
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ R ε : ℝ, 0 ≤ R → 0 < ε →
        (L.measure.restrict coordinateChangePalmRootEvent)
          {M | ε ≤ coordinateChangeLocalizedHeightEnergy L R M} ≤
        ENNReal.ofReal
          (lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
            Real.sqrt (1 + 2 * R) / ε)
```

- The only nonstructural hypothesis is the exact variance helper `hvar`; the scale and threshold
  assumptions are `hR` and `hε`.
- The measure is the unnormalized horizontal-face restriction. The bound is Markov applied to the
  localized energy, using the preceding Palm expectation estimate.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

/-- The normalized conditional probability of a scaled local energy exceeding a fixed threshold
is bounded by its square-root moment estimate. -/
theorem coordinateChangeLocalizedHeightEnergy_scaled_measureReal_bound
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R scale ε : ℝ, 0 ≤ R → 0 < scale → 0 < ε →
      ((L.measure.restrict coordinateChangePalmRootEvent).real
        {M | ε ≤ scale * coordinateChangeLocalizedHeightEnergy L R M}) /
        lozengeOrientationDensity L 2 ≤
      16 * C' * R ^ 2 * Real.sqrt (1 + 2 * R) * scale / ε := by
  letI : IsProbabilityMeasure L.measure := L.probability
  obtain ⟨C', hC', hMarkov⟩ := coordinateChangeLocalizedHeightEnergy_markov L hvar
  refine ⟨C', hC', ?_⟩
  intro R scale ε hR hscale hε
  let μM := L.measure.restrict coordinateChangePalmRootEvent
  have hthreshold : {M : PlaneHoneycombMatching |
      ε ≤ scale * coordinateChangeLocalizedHeightEnergy L R M} =
      {M | ε / scale ≤ coordinateChangeLocalizedHeightEnergy L R M} := by
    ext M
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      exact (div_le_iff₀ hscale).2 (by simpa [mul_comm] using h)
    · intro h
      simpa [mul_comm] using (div_le_iff₀ hscale).1 h
  have hmarkov := hMarkov R (ε / scale) hR (div_pos hε hscale)
  rw [← hthreshold] at hmarkov
  have harg :
      (lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
        Real.sqrt (1 + 2 * R)) / (ε / scale) =
      lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
        Real.sqrt (1 + 2 * R) * scale / ε := by
    field_simp [ne_of_gt hε, ne_of_gt hscale]
  rw [harg] at hmarkov
  have hρnonneg : 0 ≤ lozengeOrientationDensity L 2 := (L.density_positive 2).le
  have hU : 0 ≤
      lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
        Real.sqrt (1 + 2 * R) * scale / ε := by positivity
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  have htoReal' : (μM {M | ε ≤ scale * coordinateChangeLocalizedHeightEnergy L R M}).toReal ≤
      lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
        Real.sqrt (1 + 2 * R) * scale / ε := by
    simpa [ENNReal.toReal_ofReal hU] using htoReal
  have hρ : 0 < lozengeOrientationDensity L 2 := L.density_positive 2
  calc
    _ = (μM {M | ε ≤ scale * coordinateChangeLocalizedHeightEnergy L R M}).toReal /
        lozengeOrientationDensity L 2 := rfl
    _ ≤ (lozengeOrientationDensity L 2 * (16 * C') * R ^ 2 *
          Real.sqrt (1 + 2 * R) * scale / ε) /
        lozengeOrientationDensity L 2 :=
      div_le_div_of_nonneg_right htoReal' hρ.le
    _ = 16 * C' * R ^ 2 * Real.sqrt (1 + 2 * R) * scale / ε := by
      field_simp [ne_of_gt hρ, ne_of_gt hε]
      <;> ring

/-! ### HELPER Statement — normalized Palm energy tail

`coordinateChangeLocalizedHeightEnergy_scaled_measureReal_bound` states, verbatim:

```lean
theorem coordinateChangeLocalizedHeightEnergy_scaled_measureReal_bound
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ R scale ε : ℝ, 0 ≤ R → 0 < scale → 0 < ε →
      ((L.measure.restrict coordinateChangePalmRootEvent).real
        {M | ε ≤ scale * coordinateChangeLocalizedHeightEnergy L R M}) /
        lozengeOrientationDensity L 2 ≤
      16 * C' * R ^ 2 * Real.sqrt (1 + 2 * R) * scale / ε
```

- The common moment constant `C'` works for every radius, positive scale factor, and threshold.
- The restricted measure is normalized by the positive orientation-2 density, yielding the
  source's conditional Palm probability bound.
- This is the explicit moment/Markov estimate used for the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

/-- The square-root growth envelope is sublinear in the scale parameter. -/
theorem coordinateChange_sqrtLinear_div_tendsto_zero (a : ℝ) (ha : 0 ≤ a) :
    Filter.Tendsto (fun k : ℝ => Real.sqrt (1 + a * k) / k) atTop (𝓝 0) := by
  have hinv : Filter.Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hinvSq : Filter.Tendsto (fun k : ℝ => k⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa [pow_two] using hinv.mul hinv
  have hinvSq' : Filter.Tendsto (fun k : ℝ => (k ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using hinvSq
  have hconst : Filter.Tendsto (fun _ : ℝ => a) atTop (𝓝 a) :=
    tendsto_const_nhds
  have hmul : Filter.Tendsto (fun k : ℝ => a * k⁻¹) atTop (𝓝 0) := by
    simpa using hconst.mul hinv
  have hlin : Filter.Tendsto (fun k : ℝ => (k ^ 2)⁻¹ + a * k⁻¹) atTop (𝓝 0) := by
    simpa using hinvSq'.add hmul
  have hsqrt : Filter.Tendsto
      (fun k : ℝ => Real.sqrt ((k ^ 2)⁻¹ + a * k⁻¹)) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp hlin
  have heq : (fun k : ℝ => Real.sqrt (1 + a * k) / k) =ᶠ[atTop]
      (fun k => Real.sqrt ((k ^ 2)⁻¹ + a * k⁻¹)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hkpos
    have harg : (1 + a * k) / k ^ 2 = (k ^ 2)⁻¹ + a * k⁻¹ := by
      field_simp [ne_of_gt hkpos]
      <;> ring
    have hroot : Real.sqrt (k ^ 2) = k := by
      rw [Real.sqrt_sq_eq_abs, abs_of_pos hkpos]
    have hdiv := Real.sqrt_div (by positivity : 0 ≤ 1 + a * k) (k ^ 2)
    calc
      Real.sqrt (1 + a * k) / k = Real.sqrt (1 + a * k) / Real.sqrt (k ^ 2) := by
        rw [hroot]
      _ = Real.sqrt ((1 + a * k) / k ^ 2) := hdiv.symm
      _ = Real.sqrt ((k ^ 2)⁻¹ + a * k⁻¹) := by rw [harg]
  exact Filter.Tendsto.congr' heq.symm hsqrt

/-- The localized square-energy error tends to zero in conditional Palm probability, with the
`k⁻³` scaling from the proof of Proposition 6.6 [`prop:physical-height-transfer`]. -/
theorem coordinateChangeLocalizedHeightEnergy_scaled_probability_tendsto_zero
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (Ctest Cloc ε : ℝ) (hCtest : 0 < Ctest) (hCloc : 0 ≤ Cloc)
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun k : ℝ =>
        ((L.measure.restrict coordinateChangePalmRootEvent).real
          {M | ε ≤ (Ctest / k ^ 3) *
            coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
          lozengeOrientationDensity L 2)
      atTop (𝓝 0) := by
  obtain ⟨C', hC', hMarkov⟩ :=
    coordinateChangeLocalizedHeightEnergy_scaled_measureReal_bound L hvar
  let A : ℝ := 16 * C' * Ctest * Cloc ^ 2 / ε
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hupper : Filter.Tendsto
      (fun k : ℝ => A * Real.sqrt (1 + (2 * Cloc) * k) / k) atTop (𝓝 0) := by
    have hratio := coordinateChange_sqrtLinear_div_tendsto_zero
      (2 * Cloc) (by positivity)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_const_nhds (x := A)).mul hratio
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hup := (Metric.tendsto_nhds.mp hupper) δ hδ
  filter_upwards [hup, eventually_gt_atTop (0 : ℝ)] with k hdist hkpos
  have hupper_lt : A * Real.sqrt (1 + (2 * Cloc) * k) / k < δ := by
    have hnonneg : 0 ≤ A * Real.sqrt (1 + (2 * Cloc) * k) / k := by
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact hdist
  have hR : 0 ≤ Cloc * k := mul_nonneg hCloc hkpos.le
  have hscale : 0 < Ctest / k ^ 3 := div_pos hCtest (pow_pos hkpos 3)
  have hprob := hMarkov (Cloc * k) (Ctest / k ^ 3) ε hR hscale hε
  have hprobNonneg : 0 ≤
      ((L.measure.restrict coordinateChangePalmRootEvent).real
        {M | ε ≤ (Ctest / k ^ 3) *
          coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
        lozengeOrientationDensity L 2 := by
    exact div_nonneg measureReal_nonneg (L.density_positive 2).le
  have hprobBound :
      ((L.measure.restrict coordinateChangePalmRootEvent).real
        {M | ε ≤ (Ctest / k ^ 3) *
          coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
        lozengeOrientationDensity L 2 ≤
      A * Real.sqrt (1 + (2 * Cloc) * k) / k := by
    calc
      _ ≤ 16 * C' * (Cloc * k) ^ 2 * Real.sqrt (1 + 2 * (Cloc * k)) *
          (Ctest / k ^ 3) / ε := hprob
      _ = A * Real.sqrt (1 + (2 * Cloc) * k) / k := by
        dsimp [A]
        field_simp [ne_of_gt hkpos, ne_of_gt hε]
        <;> ring
  calc
    dist
        (((L.measure.restrict coordinateChangePalmRootEvent).real
          {M | ε ≤ (Ctest / k ^ 3) *
            coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
          lozengeOrientationDensity L 2) 0 =
        ((L.measure.restrict coordinateChangePalmRootEvent).real
          {M | ε ≤ (Ctest / k ^ 3) *
            coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
          lozengeOrientationDensity L 2 := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hprobNonneg]
    _ ≤ A * Real.sqrt (1 + (2 * Cloc) * k) / k := hprobBound
    _ < δ := hupper_lt

/-! ### HELPER Statement — scaled Palm energy converges in probability

`coordinateChangeLocalizedHeightEnergy_scaled_probability_tendsto_zero` states, verbatim:

```lean
theorem coordinateChangeLocalizedHeightEnergy_scaled_probability_tendsto_zero
    (L : StationaryErgodicLozengeLaw)
    (hvar : HmsosDiagonalHeightSecondMoment L)
    (Ctest Cloc ε : ℝ) (hCtest : 0 < Ctest) (hCloc : 0 ≤ Cloc)
    (hε : 0 < ε) :
    Filter.Tendsto
      (fun k : ℝ =>
        ((L.measure.restrict coordinateChangePalmRootEvent).real
          {M | ε ≤ (Ctest / k ^ 3) *
            coordinateChangeLocalizedHeightEnergy L (Cloc * k) M}) /
          lozengeOrientationDensity L 2)
      atTop (𝓝 0)
```

- The law and exact variance helper are `L` and `hvar`; the fixed error, localization, and tail
  constants are `Ctest`, `Cloc`, and `ε`.
- The tail is measured under horizontal-face conditioning, normalized by the positive orientation
  density.
- Markov and the diagonal-ball area estimate reduce the bound to
  `sqrt (1 + 2 * Cloc * k) / k`, which tends to zero.
- Source: the moment/Markov part of the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

/-! ### HELPER Statement — bounded-ball square integrability

`coordinateChangeCenteredHeight_sq_integrableOnFiniteProduct` states, verbatim:

```lean
theorem coordinateChangeCenteredHeight_sq_integrableOnFiniteProduct
    (L : StationaryErgodicLozengeLaw) (R : ℝ) (hR : 0 ≤ R)
    (ν : Measure PlaneHoneycombMatching) [IsFiniteMeasure ν] :
    Integrable (fun p : DiagonalPoint × PlaneHoneycombMatching =>
      |coordinateChangeCenteredHeight L p.2 p.1| ^ 2)
      ((volume.restrict (Metric.closedBall (0 : DiagonalPoint) R)).prod ν)
```

- The matching law is any finite measure `ν`; the localized coordinate variable is evaluated at
  the matching `p.2` and point `p.1`.
- The finite spatial region is the closed ball of radius `R`, with `hR` ensuring the deterministic
  envelope is nonnegative.
- The result follows from joint measurability and the deterministic lift Lipschitz bound; it does
  not use the logarithmic variance helper.
- Source motivation: the localized square integral in the proof of Proposition 6.6 [`prop:physical-height-transfer`], §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
