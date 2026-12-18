-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSelectedPrefactor
public import TiltedIsing.Impl.RG.DensityWardSelectedUVAnalytic
import TiltedIsing.Impl.Reference.C3WardPuncturedTest
public import TiltedIsing.Impl.RG.DensityWardUVSelectedPointProfile

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters TwoBlock

/-- Holomorphy of the tested UV term and of the tested Ward amplitude. -/
@[expose] def Packet8ShortLagEndpointTests {ι : Type*} (r R : ℝ)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) : Prop :=
  ∀ i w (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
    let χ : ℝ := ((w : ℤˣ) : ℤ)
    AnalyticOnNhd ℂ (fun g => ∫ p, φ p • uv i w g p) (ball 0 r) ∧
    AnalyticOnNhd ℂ (fun g => ∫ p, φ p •
      (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) (ball 0 r)

/-- Identify the tested UV profile with the analytic zero-stop limit and
use the calibrated Ward amplitude on the same subdisc. -/
theorem packet8_shortLagWardEndpointTests_of_zeroStopLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (Q : (W.weights × DressedSourceParameter s.val b) → GMT20WardTorusParameters)
    {R : ℝ} (uv : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) :
    ∃ d > 0, ∃ A : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → (ℝ × ℝ) → ℂ,
      (∀ i w g, g ∈ ball (0 : ℂ) d → Continuous (A i w g) ∧ A i w g 0 ≠ 0) ∧
      (∀ i w (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
        let χ : ℝ := ((w : ℤˣ) : ℤ)
        ∀ g, (∫ p, φ p • (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) =
          packet7C3WardTestedPlaneValue (packet7C3SelectedChart P i) (Q i) w w (fun p => (φ p : ℂ)) g) ∧
      ∀ {r : ℝ}, r ≤ d →
        (∀ i w (F : Fin 2 → (ℝ × ℝ) → ℂ), (∀ k, HasCompactSupport (F k)) →
          let D := packet7C3SelectedChart P i
          let G := packet7C3Parameters D
          let φ p := F 0 (G.chart (-p)) * F 1 (G.chart p)
          Continuous φ → HasCompactSupport φ →
          ∀ g ∈ ball (0 : ℂ) r, Tendsto
            (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
              scalarPart (packet7C3WardZeroStopWeights D g L.val N w w (F 0) (F 1)).1.mixedLog)
            atTop (𝓝 (∫ p, φ p * uv i w g p))) →
        Packet8ShortLagEndpointTests r R uv A := by
  obtain ⟨dA, hdA, hA⟩ := selectedTestedWardCanonicalPrefactor P
  obtain ⟨dUV, hdUV, hUV⟩ := selectedWardTestedUV_analytic_and_iteratedPlane P
  choose A hContinuous hWard using fun i w => hA i (Q i) w
  refine ⟨min dA dUV, lt_min hdA hdUV, A, ?_,
    fun i w φ hφ hc => (hWard i w φ hφ hc).1, ?_⟩
  · exact fun i w g hg => hContinuous i w g (ball_subset_ball (min_le_left ..) hg)
  intro r hr hLimit
  unfold Packet8ShortLagEndpointTests
  intro i w φ hφ hc hs
  let ψ : (ℝ × ℝ) → ℂ := fun p => φ p
  have hSupport : Function.support ψ = Function.support φ := by
    ext p
    simp [ψ, Function.mem_support]
  have hTop : tsupport ψ = tsupport φ := congrArg closure hSupport
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hc₁, hc₂, hJ₂Support, _, _, hRead⟩ :=
    packet7C3WardFourierProfiles_of_puncturedTest isOpen_ball ψ
      (Complex.ofRealCLM.contDiff.comp hφ) (by simpa only [HasCompactSupport, hTop] using hc)
      (hTop.symm ▸ hs)
  let J : Fin 2 → (ℝ × ℝ) → ℂ := ![J₁, J₂]
  let G := packet7C3Parameters (packet7C3SelectedChart P i)
  let F k := J k ∘ G.chartInv
  have hChart : Continuous G.chart := by
    unfold GMT20Parameters.chart
    fun_prop
  have hF : ∀ k, HasCompactSupport (F k) := by
    intro k
    have hcJ : HasCompactSupport (J k) := by fin_cases k <;> assumption
    apply HasCompactSupport.of_support_subset_isCompact (hcJ.image hChart)
    intro p hp
    exact ⟨G.chartInv p, subset_closure hp, G.chart_chartInv p⟩
  have hTest : (fun p => F 0 (G.chart (-p)) * F 1 (G.chart p)) = ψ := by
    funext p
    simpa [F, J, G.chartInv_chart] using hRead p
  have hsUV : ball (0 : ℂ) r ⊆ ball 0 dUV := ball_subset_ball (hr.trans (min_le_right dA dUV))
  have hTestC : Continuous (fun p => F 0 (G.chart (-p)) * F 1 (G.chart p)) :=
    hTest.symm ▸ (Complex.continuous_ofReal.comp hφ.continuous)
  have hTestCompact : HasCompactSupport (fun p => F 0 (G.chart (-p)) * F 1 (G.chart p)) :=
    hTest.symm ▸ (by simpa only [HasCompactSupport, hTop] using hc : HasCompactSupport ψ)
  obtain ⟨value, hAnalytic, hValue⟩ := hUV i (fun _ => w) F hF hTestC hTestCompact
  refine ⟨(hAnalytic.mono hsUV).congr isOpen_ball (fun g hg => ?_),
    (hWard i w φ hφ.continuous hc).2.mono (ball_subset_ball (hr.trans (min_le_left ..)))⟩
  have h := hLimit i w F hF hTestC hTestCompact g hg
  change Tendsto _ atTop (𝓝 (∫ p, (F 0 (G.chart (-p)) * F 1 (G.chart p)) * uv i w g p)) at h
  rw [show (fun p => (F 0 (G.chart (-p)) * F 1 (G.chart p)) * uv i w g p) =
    (fun p => ψ p * uv i w g p) from congrArg (fun f p => f p * uv i w g p) hTest] at h
  simpa only [ψ, ← Complex.real_smul] using tendsto_nhds_unique (hValue g (hsUV hg)) h

/-- The physical zero-stop UV profile and the calibrated amplitude supply
both endpoint tests, and the corresponding spatial clauses on the shared disc. -/
theorem packet8_shortLagWardEndpointTests_of_selectedMember
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (Q : (W.weights × DressedSourceParameter s.val b) → GMT20WardTorusParameters)
    {rNative : ℝ} (hrNative : 0 < rNative) (R : ℝ) :
    ∃ r > 0, r ≤ rNative ∧
      ∃ uv A : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → (ℝ × ℝ) → ℂ,
        (∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R)) ∧
        (∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0) ∧
        (∀ i w (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
          let χ : ℝ := ((w : ℤˣ) : ℤ)
          ∀ g, (∫ p, φ p • (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) =
            packet7C3WardTestedPlaneValue (packet7C3SelectedChart P i) (Q i) w w (fun p => (φ p : ℂ)) g) ∧
        Packet8ShortLagEndpointTests r R uv A ∧
        (∀ i w (F : Fin 2 → (ℝ × ℝ) → ℂ), (∀ k, HasCompactSupport (F k)) →
          let D := packet7C3SelectedChart P i
          let G := packet7C3Parameters D
          let φ p := F 0 (G.chart (-p)) * F 1 (G.chart p)
          Continuous φ → HasCompactSupport φ →
          ∀ g ∈ ball (0 : ℂ) r, Tendsto
            (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
              scalarPart (packet7C3WardZeroStopWeights D g L.val N w w (F 0) (F 1)).1.mixedLog)
            atTop (𝓝 (∫ p, φ p * uv i w g p))) := by
  obtain ⟨dUV, hdUV, uv, hUV, hLimit⟩ := selectedWardUVPointProfile P
  obtain ⟨dA, hdA, A, hA, hWardValue, hEndpoint⟩ :=
    packet8_shortLagWardEndpointTests_of_zeroStopLimits P Q (R := R) uv
  let r := min rNative (min dUV dA)
  have hU : r ≤ dUV := (min_le_right ..).trans (min_le_left ..)
  have hW : r ≤ dA := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r, lt_min hrNative (lt_min hdUV hdA), min_le_left .., uv, A,
    fun i w g hg => hUV i w g (ball_subset_ball hU hg) R, ?_, hWardValue,
    hEndpoint hW ?_, ?_⟩
  · intro i w g hg
    obtain ⟨hCont, hNonzero⟩ := hA i w g (ball_subset_ball hW hg)
    exact ⟨hCont.continuousOn, hNonzero⟩
  · intro i w F hF D G φ hφ hc g hg
    exact hLimit i w F hF hφ hc g (ball_subset_ball hU hg)
  · intro i w F hF D G φ hφ hc g hg
    exact hLimit i w F hF hφ hc g (ball_subset_ball hU hg)

end TiltedIsing.Impl.RG.Weak51
