-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Native fixed-period cancellation by analytic continuation -/

@[expose] public section

open Filter
open scoped FourierTransform SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open TwoBlock GMT20Parameters

/-- The fixed-period native cancellation on the annular transported lists
used by the derivative-first core. -/
def Packet9NativeFixedPeriodCancellationOn
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
    ∀ a : Fin m → TiltedIsing.Impl.Height.EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a →
    ∃ k₁ : ℕ+,
      ∀ k : ℕ+, k₁ ≤ k → ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
        let J := fun i ω => packet9TransportedSourceR c (a i) k ω
        Tendsto (fun N : ℤ => packet9FiniteCumulant D u J L N) atTop (nhds 0)

/-- The frozen-profile Taylor cancellation required by the native current
argument, stated before taking the selected real coupling. -/
def Packet9NativeFixedPeriodFrozenTaylorOn
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
    ∀ a : Fin m → TiltedIsing.Impl.Height.EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a →
    ∃ k₁ : ℕ+,
      ∀ k : ℕ+, k₁ ≤ k → ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
        ∃ r : NNReal, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
          0 < r ∧
          AnalyticOnNhd ℂ
            (fun z : ℂ => gmt20UVFirstCumulant (packet7C3Parameters D)
              packet7C3UVProfile packet7Gaussian z
              (packet9BareProfileFourier
                (fun i ω => packet9TransportedSourceR c (a i) k ω)
                (packet9InitialDensity D u)) L)
            (Metric.ball 0 (r : ℝ)) ∧
          HasFPowerSeriesOnBall
            (fun z : ℂ => gmt20UVFirstCumulant (packet7C3Parameters D)
              packet7C3UVProfile packet7Gaussian z
              (packet9BareProfileFourier
                (fun i ω => packet9TransportedSourceR c (a i) k ω)
                (packet9InitialDensity D u)) L)
            p 0 r ∧
          (∀ n, p n = 0) ∧ (u : ℂ) ∈ Metric.ball 0 (r : ℝ)

/-- The already-required UV-first convergence, on the same stopped lists
and the same fixed period. -/
def Packet9NativeFixedPeriodUVLimitOn
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ ε R S,
    ∀ a : Fin m → TiltedIsing.Impl.Height.EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a →
    ∃ k₁ : ℕ+,
      ∀ k : ℕ+, k₁ ≤ k → ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 →
        Packet9UVFirstLimit D u
          (fun i ω => packet9TransportedSourceR c (a i) k ω)

/-- Annular Fourier support forces each stopped transported source to have
zero spatial mean. -/
theorem packet9_transportedSourceR_integral_eq_zero
    {m : ℕ} {ε R : ℝ} {S : ℕ × ℕ → ℝ}
    {a : Fin m → TiltedIsing.Impl.Height.EdgeSourceProfiles}
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a)
    (c : Fin 3 → Bool → ℂ) (k : ℕ+) (i : Fin m) (ω : Bool) :
    ∫ x, packet9TransportedSourceR c (a i) k ω x = 0 := by
  have hnot := packet9_transportedSource_fourier_zero_notMem ha c k i ω
  have hzero : (𝓕 (⇑(packet9TransportedSourceR c (a i) k ω) :
      ReferenceSamplingPlane → ℂ)) 0 = 0 := by
    rw [packet9TransportedSourceR_fourier_eq]
    have h := image_eq_zero_of_notMem_tsupport hnot
    simpa using h
  have hEval : (𝓕 (⇑(packet9TransportedSourceR c (a i) k ω) :
      ReferenceSamplingPlane → ℂ)) 0 =
      ∫ x, packet9TransportedSourceR c (a i) k ω x := by
    rw [Real.fourier_eq]
    simp
  exact hEval.symm.trans hzero

/-- The identity theorem propagates a zero Taylor germ through the common
coupling disc. -/
theorem packet9_analytic_eq_zero_of_zeroTaylor
    {R : NNReal} (hR : 0 < R) {f : ℂ → ℂ}
    (hAnalytic : AnalyticOnNhd ℂ f (Metric.ball 0 (R : ℝ)))
    (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hSeries : HasFPowerSeriesOnBall f p 0 R)
    (hCoeff : ∀ n, p n = 0)
    {z : ℂ} (hz : z ∈ Metric.ball 0 (R : ℝ)) : f z = 0 := by
  have hp : p = 0 := funext hCoeff
  rw [hp] at hSeries
  have hLocal : f =ᶠ[nhds (0 : ℂ)] 0 := hSeries.eventually_eq_zero
  have hEq := hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    Metric.isPreconnected_ball (Metric.mem_ball_self (by exact_mod_cast hR)) hLocal
  exact hEq hz

/-- At one fixed adapted period, a frozen numerical source calibration with
zero coupling Taylor coefficients forces the cutoff cumulant to vanish at
the selected coupling. The calibration is fixed at `u` throughout analytic
continuation, as required by the native cancellation argument. -/
theorem packet9_nativeFixedPeriodCumulant_tendsto_zero_of_frozenProfileZeroTaylor
    (D : AdaptedInfraredCutoffData) (u : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (L : ℝ) (hL : 8 ≤ packet9TorusSize D L 0)
    {R : NNReal} (hR : 0 < R)
    (hAnalytic : AnalyticOnNhd ℂ
      (fun z : ℂ => gmt20UVFirstCumulant (packet7C3Parameters D)
        packet7C3UVProfile packet7Gaussian z
        (packet9BareProfileFourier J (packet9InitialDensity D u)) L)
      (Metric.ball 0 (R : ℝ)))
    (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hSeries : HasFPowerSeriesOnBall
      (fun z : ℂ => gmt20UVFirstCumulant (packet7C3Parameters D)
        packet7C3UVProfile packet7Gaussian z
        (packet9BareProfileFourier J (packet9InitialDensity D u)) L)
      p 0 R)
    (hCoeff : ∀ n, p n = 0)
    (hu : (u : ℂ) ∈ Metric.ball 0 (R : ℝ))
    (hUV : Packet9UVFirstLimit D u J) :
    Tendsto (fun N : ℤ => packet9FiniteCumulant D u J L N) atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := hUV L hL
  have hZero := packet9_analytic_eq_zero_of_zeroTaylor hR hAnalytic p hSeries hCoeff hu
  have hValue : packet9UVFirstCumulant D u J L = K := hK.limUnder_eq
  have hFrozenValue : gmt20UVFirstCumulant (packet7C3Parameters D)
      packet7C3UVProfile packet7Gaussian (u : ℂ)
      (packet9BareProfileFourier J (packet9InitialDensity D u)) L = K := by
    simpa only [packet9UVFirstCumulant] using hValue
  have hKZero : K = 0 := hFrozenValue.symm.trans hZero
  simpa [hKZero] using hK

/-- The zero Taylor coefficients and the UV-first limit give the fixed-period
native cancellation while keeping the numerical calibration frozen at `u`. -/
theorem packet9_nativeFixedPeriodCancellationOn_of_frozenTaylor_and_uvLimit
    (D : AdaptedInfraredCutoffData) (u : ℝ) (c : Fin 3 → Bool → ℂ)
    (hTaylor : Packet9NativeFixedPeriodFrozenTaylorOn D u c)
    (hUV : Packet9NativeFixedPeriodUVLimitOn D u c) :
    Packet9NativeFixedPeriodCancellationOn D u c := by
  intro m hm ε R S a ha
  obtain ⟨k₁, hAt⟩ := hTaylor m hm ε R S a ha
  obtain ⟨k₂, hUVAt⟩ := hUV m hm ε R S a ha
  refine ⟨max k₁ k₂, ?_⟩
  intro k hk L hL
  have hk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : k₂ ≤ k := (le_max_right _ _).trans hk
  obtain ⟨r, p, hr, hAnalytic, hSeries, hCoeff, hu⟩ := hAt k hk₁ L hL
  exact packet9_nativeFixedPeriodCumulant_tendsto_zero_of_frozenProfileZeroTaylor
    D u L hL (m := m) (J := fun i ω => packet9TransportedSourceR c (a i) k ω)
    hr hAnalytic p hSeries hCoeff hu
    (hUVAt k hk₂ L hL)

/-- The fixed-period cancellation for one selected trace, with the reference,
coupling, and chirality transport all fixed by that same trace and density record. -/
theorem packet9_nativeFixedPeriodCancellation_of_selectedTrace
    {F : Family} {hF : Admissible F} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx)
    (J : Packet8StoppedReferenceAt A.trajectory.native
      (packet8_stoppedReference_of_packet5On P).ρ
      (packet8_stoppedReference_of_packet5On P).σ)
    (C : ℝ)
    (hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C))
    (hTaylor : Packet9NativeFixedPeriodFrozenTaylorOn A.trajectory.native
      ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
        A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c))
    (hUV : Packet9NativeFixedPeriodUVLimitOn A.trajectory.native
      ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
        A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c)) :
    Packet9NativeFixedPeriodCancellationOn A.trajectory.native
      ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
        A.trajectory.quarticLimit)
      (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c) := by
  exact packet9_nativeFixedPeriodCancellationOn_of_frozenTaylor_and_uvLimit
    A.trajectory.native
    ((packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos).coupling
      A.trajectory.quarticLimit)
    (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c)
    hTaylor hUV

#print Packet9NativeFixedPeriodCancellationOn
#print Packet9NativeFixedPeriodFrozenTaylorOn
#print Packet9NativeFixedPeriodUVLimitOn
#print packet9_transportedSourceR_integral_eq_zero
#print packet9_nativeFixedPeriodCancellationOn_of_frozenTaylor_and_uvLimit
#print packet9_nativeFixedPeriodCancellation_of_selectedTrace
#print packet9_analytic_eq_zero_of_zeroTaylor
#print packet9_nativeFixedPeriodCumulant_tendsto_zero_of_frozenProfileZeroTaylor

end TiltedIsing.Impl.RG.Weak51
