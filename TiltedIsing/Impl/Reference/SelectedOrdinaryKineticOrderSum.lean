-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticMoment
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
import Mathlib.Tactic

/-! # Signed quadratic coefficients summed over the native connected orders -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

attribute [local instance] resumFinite resumNormed resumAlgebra resumComplete

private theorem nativeKineticSuccessor_hasSum_of_vacuum
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
    let A := nativeCenteredLogCoefficient D g 1 L j 0 0
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
      packet7Gaussian g L N) ≠ 0) →
    (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
    Summable (fun n => ‖scalarPart (A n)‖) →
    HasSum (fun n => nativeKineticTestTwo c L (A (n+1)))
      (nativeKineticTestTwo c L (V (j+1) L)) := by
  intro c Q V A hUV hIR hVac
  let X := substitute (gmt20NativeShellInput Q c L (nativeStepRatio D g j) (V j L))
  let C := nativeReceivingCovariance D g L j
  have hA (n : ℕ) : A n = stepLogCoefficient C X n := by
    simp only [A, nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one, C, X, Q, c, V]
  have hVac' : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) := by
    simpa only [← hA] using hVac
  have hX : scalarPart X = 0 := scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  have hEven : parityMap _ (splitAlg X) = splitAlg X := parityMap_split_nativeReceivingExponent D g L j
  have hNorm := summable_norm_stepLogCoefficient_of_vacuumLog C hX hEven hVac'
  have hNormLog : Summable (fun n => ‖A n‖) := by simpa only [hA] using hNorm
  have hPair (n : ℤ × ℤ) :
      Summable (fun k => ‖nativeSourceProbe c L n 1 1 (A k)‖) := by
    let read := nativeSourceProbe c L n 1 1
    let targetAddGroup : IsTopologicalAddGroup (Alg (irDim c L)) :=
      SeminormedAddCommGroup.toIsTopologicalAddGroup
    let targetBoundedSMul : IsBoundedSMul ℂ (Alg (irDim c L)) :=
      IsBoundedSMul.of_norm_smul_le (resumAlgebra _).norm_smul_le
    let targetContinuousSMul : ContinuousSMul ℂ (Alg (irDim c L)) := IsBoundedSMul.continuousSMul
    exact (hNormLog.of_norm.hasSum.map read read.continuous_of_finiteDimensional).summable.norm
  have hActual := nativeKineticTestTwo_succ_hasSum_of_connected D g hL j hUV hIR hVac
    (fun n _ => hPair n)
  rw [← nativeKineticTestTwo_eq_grad] at hActual
  have hZero : A 0 = 0 := by
    rw [hA]
    simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  change HasSum (fun n => nativeKineticTestTwo c L (A n)) _ at hActual
  have h := (hasSum_nat_add_iff' 1).mpr hActual
  simp only [Finset.sum_range_one, hZero, map_zero, sub_zero] at h
  exact h

/-- A signed quadratic reconstruction at each positive connected order
gives the kinetic limit of the actual native successor. Summability of the
ordinary vacuum series supplies the finite logarithm and its four mode
readouts. The weighted envelope pays for both summing the signed orders
and controlling the individual displacement moments. -/
theorem selectedNativeKineticSuccessor_of_weightedQuadraticOrders
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (r κ : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ)
    {I : ℕ → Type*} (β : ∀ n, I n → Fin 2 → Bool × Bool)
    (μ : ℝ → ∀ n, I n → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : ∀ n, I n → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L n i, IsFiniteMeasure (μ L n i).variation] [∀ n i, IsFiniteMeasure (ν n i).variation]
    (hVar : ∀ n i, Tendsto (fun L => VectorMeasure.etvDist (μ L n i) (ν n i)) atTop (𝓝 0))
    (E : ∀ n, I n → ℝ≥0∞) (hE : (∑' n, ∑' i, E n i) ≠ ⊤) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (t^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
    let A (L : ℝ) := nativeCenteredLogCoefficient D g 1 L j 0 0
    let R (L : ℝ) n (i : I n) := (↑(t*L) : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L (t*L) a (nativeKineticTestTwo c L) 2 (β n i) (x ∘ Sum.inl)
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ L n i]
    (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      ∀ n i, (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ L n i).variation) ≤ E n i) →
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c
        packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (A L n)‖) ∧
      ∀ n, HasSum (R L n) (nativeKineticTestTwo c L (A L (n+1)))) →
    ∃ v : ℂ, Tendsto (fun L => nativeKineticTestTwo c L (V (j+1) L)) atTop (𝓝 v) ∧
      ‖nativeStepRatio D g (j+1)‖ₑ ≤ ENNReal.ofReal r⁻¹ * (∑' n, ∑' i, E n i) := by
  classical
  intro c t Q a V A R hMass hFinite
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hEflat : (∑' p : Σ n, I n, E p.1 p.2) ≠ ⊤ := by
    rwa [ENNReal.tsum_sigma']
  have hMom (p : Σ n, I n) :
      Integrable (fun x => ‖x (.inl 1) - x (.inl 0)‖^2) (ν p.1 p.2).variation := by
    apply selectedOrdinaryQuadratic_secondMoment_integrable_of_weightedLimit t r κ ht hr hκ
      (fun L => μ L p.1 p.2) _ (hVar p.1 p.2) (E p.1 p.2)
      ((ENNReal.le_tsum (f := fun p : Σ n, I n => E p.1 p.2) p).trans_lt
        (lt_top_iff_ne_top.mpr hEflat)).ne
    exact hMass.mono fun L hL hT => hL hT p.1 p.2
  have hSeries : ∀ᶠ L : ℝ in atTop,
      HasSum (fun p : Σ n, I n => R L p.1 p.2) (nativeKineticTestTwo c L (V (j+1) L)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D, hMass, hFinite]
      with L hL hModes hM H
    obtain ⟨hUV, hIR, hVac, hOrder⟩ := H
    let periodPositive : Fact (0 < r*(t*L)) := ⟨mul_pos hr (mul_pos ht hL)⟩
    have hR (p : Σ n, I n) :
        ‖R L p.1 p.2‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc/r) * E p.1 p.2 :=
      (selectedOrdinaryQuadraticRetainedRead_enorm_le D hL hModes r κ hr hκ
        (β p.1 p.2) (μ L p.1 p.2)).trans (mul_le_mul' le_rfl (hM (mul_pos ht hL) p.1 p.2))
    have hNorm : Summable (fun p : Σ n, I n => ‖R L p.1 p.2‖) := by
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hR) ?_).ne
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hEflat)
    have hActual' := nativeKineticSuccessor_hasSum_of_vacuum D g hL j hUV hIR hVac
    have hFlat := hNorm.of_norm.hasSum
    exact (hFlat.sigma hOrder).unique hActual' ▸ hFlat
  obtain ⟨hLimit, hBound⟩ := selectedNativeKineticSuccessor_of_signedQuadraticSeries D g j r κ hr hκ
    (fun p : Σ n, I n => β p.1 p.2) (fun L p => μ L p.1 p.2)
    (fun p => ν p.1 p.2) hMom (fun p => hVar p.1 p.2)
    (fun p => E p.1 p.2) hEflat (hMass.mono fun L hL hT p => hL hT p.1 p.2) hSeries
  exact ⟨_, hLimit, by rwa [ENNReal.tsum_sigma'] at hBound⟩

end TiltedIsing.Impl.Reference.Packet7R1
