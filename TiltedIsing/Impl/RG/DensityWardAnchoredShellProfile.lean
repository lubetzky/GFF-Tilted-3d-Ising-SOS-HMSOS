-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredPeriodicSum
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.Reference.ContinuumIncomingLimit

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference

private def shellDisplacement (x : Pos 0 2) : ℝ × ℝ := x (.inr 1) - x (.inr 0)

private noncomputable def shellPhase (s : ℝ) (p : ℝ × ℝ) (x : Pos 0 2) : ℂ :=
  let y := shellDisplacement x
  Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ))

private theorem continuous_shellPhase (s : ℝ) : Continuous (Function.uncurry (shellPhase s)) := by
  unfold Function.uncurry shellPhase shellDisplacement
  dsimp only
  fun_prop

private theorem norm_shellPhase (s : ℝ) (p : ℝ × ℝ) (x : Pos 0 2) :
    ‖shellPhase s p x‖ = 1 := by
  simp [shellPhase, Complex.norm_exp, Complex.mul_re]

/-- The anchored signed shell profile with its plane Fourier measure
included, so its tested read uses ordinary Lebesgue volume. -/
@[expose] noncomputable def packet8AnchoredWardShellProfile (s : ℝ)
    (ν : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure ν.variation] (p : ℝ × ℝ) : ℂ :=
  ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹ *
    ∫ᵛ x, (let y := x (.inr 1) - x (.inr 0)
      Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; ν]

/-- A finite signed anchored shell has a continuous Fourier profile at
every spatial momentum, including the origin. -/
theorem continuous_packet8AnchoredWardShellProfile (s : ℝ)
    (ν : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure ν.variation] :
    Continuous (packet8AnchoredWardShellProfile s ν) := by
  change Continuous (fun p => ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹ *
    ∫ᵛ x, shellPhase s p x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
  apply continuous_const.mul
  apply VectorMeasure.continuous_of_dominated (bound := fun _ => 1)
  · intro p
    exact ((continuous_shellPhase s).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun p => Eventually.of_forall fun x => (norm_shellPhase s p x).le
  · exact integrable_const _
  · exact Eventually.of_forall fun x =>
      (continuous_shellPhase s).comp (continuous_id.prodMk continuous_const)

/-- On the same anchored rows the tested shell volume limit is the
pairing against the spatial profile, for every compact real spectrum. -/
theorem packet8_anchoredWardShellProfile_testedVolumeLimit
    (s : ℝ) (φ : (ℝ × ℝ) → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (μ : ℝ → VectorMeasure (Pos 0 2) ℂ) (ν : VectorMeasure (Pos 0 2) ℂ)
    [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation]
    (hμ : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0)) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    Integrable (fun p => φ p • packet8AnchoredWardShellProfile s ν p) ∧
    Tendsto (fun L : ℝ => ∫ᵛ x,
        packet8PeriodicShellTest s L (fun p => (φ p : ℂ)) (x (.inr 1) - x (.inr 0)) ∂[B; μ L])
      atTop (𝓝 (∫ p, φ p • packet8AnchoredWardShellProfile s ν p)) := by
  intro B
  let a (p : ℝ × ℝ) := (φ p : ℂ)
  have ha : Continuous a := Complex.continuous_ofReal.comp hφ
  have hcA : HasCompactSupport a := hc.comp_left Complex.ofReal_zero
  refine ⟨(hφ.smul (continuous_packet8AnchoredWardShellProfile s ν)).integrable_of_hasCompactSupport
    hc.smul_right, ?_⟩
  obtain ⟨hCont, hPoint, C, _, hBound⟩ := packet8PeriodicShellTest_tendsto s a ha hcA
  let c : ℂ := ((4 * Real.pi^2 : ℝ) : ℂ)⁻¹
  let f (x : Pos 0 2) (p : ℝ × ℝ) := a p * shellPhase s p x
  have hDispl : Measurable shellDisplacement :=
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hF : Continuous (Function.uncurry f) :=
    (ha.comp continuous_snd).mul ((continuous_shellPhase s).comp
      (continuous_snd.prodMk continuous_fst))
  have hFI : Integrable (Function.uncurry f) (ν.variation.prod volume) := by
    refine ((integrable_const (μ := ν.variation) (1 : ℝ)).mul_prod
      (ha.integrable_of_hasCompactSupport hcA).norm).mono' hF.aestronglyMeasurable ?_
    exact ae_of_all _ fun q => by simp [Function.uncurry, f, norm_shellPhase]
  have hFinite := Packet7R1.tendsto_receivingIntegral_of_variation μ hμ
    (fun L x => packet8PeriodicShellTest s L a (shellDisplacement x))
    (fun x => c * ∫ p, f x p)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
      exact (hCont L hL).measurable.comp hDispl)
    (hBound.mono fun L hL x => hL (shellDisplacement x))
    (ae_of_all _ fun x => hPoint (shellDisplacement x))
  have hMeas : Measurable (fun x => ∫ p, f x p) :=
    hF.stronglyMeasurable.integral_prod_right'.measurable
  have hRead :
      (∫ᵛ x, c * (∫ p, f x p) ∂[B; ν]) =
        ∫ p, φ p • packet8AnchoredWardShellProfile s ν p := by
    rw [Packet7R1.vectorIntegral_const_mul ν c _ hMeas hFI.integral_prod_left,
      Packet7R1.vectorIntegral_integral_comm ν volume f hF.measurable hFI, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    have hPhase : Measurable (shellPhase s p) :=
      (continuous_shellPhase s).measurable.comp (measurable_const.prodMk measurable_id)
    have hPhaseI : ν.Integrable (shellPhase s p) :=
      Integrable.of_bound hPhase.aestronglyMeasurable 1
        (ae_of_all _ fun x => (norm_shellPhase s p x).le)
    change c * (∫ᵛ x, a p * shellPhase s p x ∂[B; ν]) =
      φ p • (c * ∫ᵛ x, shellPhase s p x ∂[B; ν])
    rw [Packet7R1.vectorIntegral_const_mul ν (a p) (shellPhase s p) hPhase hPhaseI, Complex.real_smul]
    dsimp only [a]
    ring
  rw [← hRead]
  exact hFinite

/-- An eventual signed anchored read supplies the tested volume clause
that the complex terminal sum and the real fixed-stop comparison share. -/
theorem packet8_shortLagShellLimit_of_anchoredScalar
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (φ : (ℝ × ℝ) → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (J₁ J₂ : (ℝ × ℝ) → ℂ)
    (μ : ℝ → VectorMeasure (Pos 0 2) ℂ) (ν : VectorMeasure (Pos 0 2) ℂ)
    [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation]
    (hμ : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0)) :
    let s := packet7InitialRadius D / 2
    let B := ContinuousLinearMap.mul ℝ ℂ
    let a₁ L := packet7C3WardPeriodizedFourier D L J₁
    let a₂ L := packet7C3WardPeriodizedFourier D L J₂
    (∀ᶠ L in atTop, packet7C3WardTestedShellScalar D g L w w (a₁ L) (a₂ L) j =
      ∫ᵛ x, packet8PeriodicShellTest s L (fun p => (φ p : ℂ)) (x (.inr 1) - x (.inr 0)) ∂[B; μ L]) →
    Integrable (fun p => φ p • packet8AnchoredWardShellProfile s ν p) ∧
    Tendsto (fun L : ℝ => packet7C3WardTestedShellScalar D g L w w (a₁ L) (a₂ L) j)
      atTop (𝓝 (∫ p, φ p • packet8AnchoredWardShellProfile s ν p)) := by
  intro s B a₁ a₂ hRead
  obtain ⟨hInt, hLim⟩ := packet8_anchoredWardShellProfile_testedVolumeLimit s φ hφ hc μ ν hμ
  exact ⟨hInt, hLim.congr' (hRead.mono fun _ h => h.symm)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
