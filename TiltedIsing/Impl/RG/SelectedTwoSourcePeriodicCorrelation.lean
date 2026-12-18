-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTwoSourceCorrelation
public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicTest
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import TiltedIsing.Impl.RG.ReferenceDensityCauchyPairing
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The periodic ordered correlation in the selected chart -/

public section

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

private theorem profile_fourier_inverse (J : 𝓢(ReferenceSamplingPlane, ℂ))
    (x : ReferenceSamplingPlane) :
    J x = (((2 * Real.pi)^2 : ℝ) : ℂ)⁻¹ * ∫ q : ℝ × ℝ, packet8ProfileFourier J q *
      Complex.exp (Complex.I * (dot q (referenceDensityPlaneCoords x) : ℝ)) := by
  let F (q : ReferenceSamplingPlane) := packet8ProfileFourier J (referenceDensityPlaneCoords q) *
    Complex.exp (Complex.I * (⟪q, x⟫_ℝ : ℂ))
  have hscale := Measure.integral_comp_smul_of_nonneg
    (volume : Measure ReferenceSamplingPlane) F (2 * Real.pi) (hR := by positivity)
  rw [show Module.finrank ℝ ReferenceSamplingPlane = 2 by simp] at hscale
  rw [← referenceDensityPlaneCoords_volumePreserving.integral_comp
    referenceDensityPlaneCoords.toHomeomorph.measurableEmbedding]
  simp only [show dot = momentumPairing from rfl, referenceDensityPlaneCoords_inner]
  rw [← Complex.ofReal_inv, ← Complex.real_smul]
  change J x = ((2 * Real.pi)^2)⁻¹ • ∫ q, F q
  rw [← hscale]
  have hinv := congrArg (fun H : 𝓢(ReferenceSamplingPlane, ℂ) => H x)
    (show 𝓕⁻ (𝓕 J) = J by simp)
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq'] at hinv
  rw [← hinv]
  apply integral_congr_ae
  filter_upwards with p
  have hcoords (a : ReferenceSamplingPlane) : (WithLp.toLp 2 ![(referenceDensityPlaneCoords a).1,
      (referenceDensityPlaneCoords a).2] : ReferenceSamplingPlane) = a := by
    change referenceDensityPlaneCoords.symm (referenceDensityPlaneCoords a) = a
    exact referenceDensityPlaneCoords.symm_apply_apply a
  simp only [F, packet8ProfileFourier, map_smul, Prod.smul_fst, Prod.smul_snd]
  have hvec : (WithLp.toLp 2 ![(2 * Real.pi) • (referenceDensityPlaneCoords p).1,
      (2 * Real.pi) • (referenceDensityPlaneCoords p).2] : ReferenceSamplingPlane) =
      (2 * Real.pi) • p := by
    simpa only [map_smul, Prod.smul_fst, Prod.smul_snd] using hcoords ((2 * Real.pi) • p)
  rw [hvec, smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul,
    real_inner_smul_left, smul_eq_mul, mul_comm (Complex.I : ℂ)]
  exact mul_comm _ _

/-- In the selected chart the inverse Fourier integral of the ordered
spectrum is the anchored Schwartz correlation in physical coordinates. -/
theorem packet8_orderedCorrelation_chartInverse (D : AdaptedInfraredCutoffData)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) (y : ℝ × ℝ) :
    let P := packet7C3Parameters D
    let s := packet7InitialRadius D / 2
    (((4 * Real.pi^2 : ℝ) : ℂ))⁻¹ *
      ∫ p : ℝ × ℝ, (packet8ProfileFourier J₁ (P.chart p) *
        packet8ProfileFourier J₂ (-P.chart p)) *
        Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ)) =
      ∫ z, J₁ (z + physical D y) * J₂ z := by
  intro P s
  rw [← packet8OrderedCorrelation_apply, profile_fourier_inverse]
  have hconst : (4 * Real.pi^2 : ℝ) = (2 * Real.pi)^2 := by ring
  rw [hconst]
  congr 1
  let F (q : ℝ × ℝ) := packet8ProfileFourier (packet8OrderedCorrelation J₁ J₂) q *
    Complex.exp (Complex.I * (dot q (referenceDensityPlaneCoords (physical D y)) : ℝ))
  have hchart : MeasurePreserving P.chartCLE := by
    refine ⟨P.chartCLE.continuous.measurable, ?_⟩
    change Measure.map (P.chartCLE.toLinearEquiv.toLinearMap : (ℝ × ℝ) → ℝ × ℝ) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := P.chartCLE.toLinearEquiv.toLinearMap) (P.chartCLE_det ▸ one_ne_zero)]
    simp [P.chartCLE_det]
  change _ = ∫ q, F q
  rw [← hchart.integral_comp P.chartCLE.toHomeomorph.measurableEmbedding F]
  apply integral_congr_ae
  filter_upwards with p
  have hhat : packet8ProfileFourier (packet8OrderedCorrelation J₁ J₂) (P.chart p) =
      packet8ProfileFourier J₁ (P.chart p) * packet8ProfileFourier J₂ (-P.chart p) := by
    simpa only [neg_neg] using packet8OrderedCorrelation_fourier_neg J₁ J₂ (-P.chart p)
  have hcoord : referenceDensityPlaneCoords (physical D y) = P.chartInvTranspose (s⁻¹ • y) := by
    unfold physical
    rfl
  have hphase : dot (P.chart p) (referenceDensityPlaneCoords (physical D y)) =
      (p.1 * y.1 + p.2 * y.2) / s := by
    rw [hcoord, P.dot_chart_chartInvTranspose]
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
    ring
  simp only [F, P.chartCLE_apply, hhat, hphase]

/-- The selected momentum grid gives an eventually bounded measurable
test on the source-slot-one anchored rows. Its plane value is the ordered
Schwartz correlation at the selected physical displacement. -/
theorem packet8_selectedPeriodicCorrelation_tendsto
    (D : AdaptedInfraredCutoffData) {U : Set (ℝ × ℝ)} {ψ : (ℝ × ℝ) → ℝ}
    {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)} (hJ : Packet8WardTestProfiles U ψ J₁ J₂) :
    let P := packet7C3Parameters D
    let s := packet7InitialRadius D / 2
    let φ (p : ℝ × ℝ) := packet8ProfileFourier J₁ (P.chart p) *
      packet8ProfileFourier J₂ (-P.chart p)
    let T (L : ℝ) (x : Pos 0 2) := packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1))
    (∀ x, Tendsto (fun L : ℝ => T L x) atTop
      (𝓝 (∫ z, J₁ (z + displacement D x) * J₂ z))) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, Measurable (T L) ∧ ∀ x, ‖T L x‖ ≤ C := by
  intro P s φ T
  let e := P.chartCLE.trans (ContinuousLinearEquiv.neg ℝ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
  have he (p : ℝ × ℝ) : e p = -P.chart p := rfl
  obtain ⟨N, _, hN, hflat⟩ := hJ.2.2.2.2.1
  have hφ (p : ℝ × ℝ) : φ p = (ψ (e p) : ℂ) := by
    have hhead : packet8ProfileFourier J₁ (P.chart p) = (ψ (e p) : ℂ) := by
      simpa only [he, neg_neg] using hJ.2.2.2.1 (e p)
    unfold φ
    rw [hhead, ← he]
    by_cases hp : e p ∈ tsupport ψ
    · rw [hflat _ (hN hp), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hp]
      simp
  have hφc : Continuous φ := by
    rw [funext hφ]
    exact (Complex.continuous_ofReal.comp hJ.1.continuous).comp e.continuous
  have hφs : HasCompactSupport φ := by
    rw [funext hφ]
    exact (hJ.2.1.comp_homeomorph e.toHomeomorph).comp_left Complex.ofReal_zero
  obtain ⟨hcont, ht, C, hC, hbound⟩ := packet8PeriodicShellTest_tendsto s φ hφc hφs
  refine ⟨fun x => ?_, C, hC, ?_⟩
  · let y := x (.inr 0) - x (.inr 1)
    change Tendsto (fun L => packet8PeriodicShellTest s L φ y) atTop
      (𝓝 (∫ z, J₁ (z + physical D y) * J₂ z))
    rw [← packet8_orderedCorrelation_chartInverse D J₁ J₂ y]
    exact ht y
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hbound] with L hL hB
    exact ⟨(hcont L hL).measurable.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)),
      fun x => hB _⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
