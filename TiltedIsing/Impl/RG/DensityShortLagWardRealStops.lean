-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagChecklist
public import TiltedIsing.Impl.RG.DensityWardSelectedPrefixVolume
import TiltedIsing.Impl.RG.DensityWardRealHasSumFromStops
import TiltedIsing.Impl.RG.SharpTwoEdgeWardReferenceBridge
import TiltedIsing.Impl.Reference.C3WardPuncturedTest

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 GMT20Parameters TwoBlock

/-- A fixed-stop identification and half-rate terminal bound give the
real Ward clause for the same punctured tests as the endpoint supplier. -/
theorem packet8_shortLagRealWard_of_fixedStopVolumes {ι : Type*}
    (D : ι → AdaptedInfraredCutoffData) (Q : ι → GMT20WardTorusParameters) {R s : ℝ}
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hWard : ∀ i w (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      let χ : ℝ := ((w : ℤˣ) : ℤ)
      ∀ g, (∫ p, φ p • (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) =
        packet7C3WardTestedPlaneValue (D i) (Q i) w w (fun p => (φ p : ℂ)) g)
    (hStops : ∀ i w (g : ℝ), |g| < s →
      ∀ (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
        ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
          HasCompactSupport J₁ → HasCompactSupport J₂ →
          tsupport J₂ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
          (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
          let G := packet7C3Parameters (D i)
          let a₁ L := packet7C3WardPeriodizedFourier (D i) L (J₁ ∘ G.chartInv)
          let a₂ L := packet7C3WardPeriodizedFourier (D i) L (J₂ ∘ G.chartInv)
          let T L H := packet7C3WardTestedTerminalScalar (D i) g L w w (a₁ L) (a₂ L) H
          let value := packet7C3WardTestedPlaneValue (D i) (Q i) w w (fun p => (φ p : ℂ)) g
          (∀ H, Tendsto (fun L : Ici (1 : ℝ) => T L.val H) atTop
            (𝓝 (value - (∫ p, φ p • uv i w g p) -
              ∑ j ∈ Finset.range H, ∫ p, φ p • S i w g j p))) ∧
          ∃ M : ℝ, ∀ H, ∀ᶠ L : ℝ in atTop, ‖T L H‖ ≤ M * decay (1/2)^H) :
    Packet8ShortLagRealWard R s uv A S := by
  intro i w g hg φ hφ hc hs
  let ψ : (ℝ × ℝ) → ℂ := fun p => φ p
  have hSupport : Function.support ψ = Function.support φ := by
    ext p
    simp [ψ, Function.mem_support]
  have hTop : tsupport ψ = tsupport φ := congrArg closure hSupport
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hc₁, hc₂, hJ₂Support, _, _, hRead⟩ :=
    packet7C3WardFourierProfiles_of_puncturedTest isOpen_ball ψ
      (Complex.ofRealCLM.contDiff.comp hφ) (by simpa only [HasCompactSupport, hTop] using hc)
      (hTop.symm ▸ hs)
  obtain ⟨hVolume, M, hPrice⟩ :=
    hStops i w g hg φ hφ hc hs J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hJ₂Support hRead
  let G := packet7C3Parameters (D i)
  have hSum :=
    testedWardRealShell_hasSum_of_fixedStopVolumes (D i) g w w
      (J₁ ∘ G.chartInv) (J₂ ∘ G.chartInv)
      (packet7C3WardTestedPlaneValue (D i) (Q i) w w ψ g) (∫ p, φ p • uv i w g p)
      (fun j => ∫ p, φ p • S i w g j p) M hVolume hPrice
  rw [hSum.tsum_eq, hWard i w φ hφ.continuous hc g]
  abel

/-- The signed real terminal limit at a fixed stop is the full Ward test
minus the UV test and the finite sum of tested shells. -/
theorem selectedWardTerminal_volume_of_prefix_and_shellLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s₀ : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s₀ b)
    (i₀ : W.weights × DressedSourceParameter s₀.val b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ d > 0, ∀ {s : ℝ}, s ≤ d →
    let I := W.weights × DressedSourceParameter s₀.val b
    let D := packet7C3SelectedChart P
    let G i := packet7C3Parameters (D i)
    ∀ (uv : I → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) (S : I → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ),
    (∀ i (g : ℝ), |g| < s →
      (∀ k, ‖nativeStepRatio (D i) (g : ℂ) k‖ < 1) ∧
      (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum (D i) (g : ℂ) L k ≠ 0)) →
    ∀ i w (g : ℝ), |g| < s → ∀ (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      φ 0 = 0 →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
        HasCompactSupport J₁ → HasCompactSupport J₂ →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
        let a₁ L := packet7C3WardPeriodizedFourier (D i) L (J₁ ∘ (G i).chartInv)
        let a₂ L := packet7C3WardPeriodizedFourier (D i) L (J₂ ∘ (G i).chartInv)
        (Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
          scalarPart (packet7C3WardZeroStopWeights (D i) g L.val N w w
            (J₁ ∘ (G i).chartInv) (J₂ ∘ (G i).chartInv)).1.mixedLog)
          atTop (𝓝 (∫ p, φ p • uv i w g p))) →
        (∀ j, Tendsto (fun L : ℝ => packet7C3WardTestedShellScalar (D i) g L w w (a₁ L) (a₂ L) j)
          atTop (𝓝 (∫ p, φ p • S i w g j p))) →
        ∀ H, Tendsto (fun L : ℝ => packet7C3WardTestedTerminalScalar (D i) g L w w (a₁ L) (a₂ L) H)
          atTop (𝓝 (packet7C3WardTestedPlaneValue (D i) ((G i).toWard 0) w w (fun p => (φ p : ℂ)) g -
            (∫ p, φ p • uv i w g p) - ∑ j ∈ Finset.range H, ∫ p, φ p • S i w g j p)) := by
  obtain ⟨d, hd, hPrefix⟩ := selectedWardPrefix_volume_of_UVLimit P i₀ ε hε hsmall
  refine ⟨d, hd, ?_⟩
  intro s hs I D G uv S hVac i w g hg φ hφ hc hZero J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hRead a₁ a₂ hUV hShell H
  have hVal : Tendsto (fun L : Ici (1 : ℝ) => L.val) atTop atTop :=
    (tendsto_comp_val_Ici_atTop (f := id) (a := (1 : ℝ))).mpr tendsto_id
  have hInv : (G i).chartCLE.symm = (G i).chartInv := by
    funext x
    apply (G i).chartCLE.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, GMT20Parameters.chartCLE_apply,
      GMT20Parameters.chart_chartInv]
  have hFourier₁ : HasCompactSupport (J₁ ∘ (G i).chartInv) := by
    rw [← hInv]
    exact hc₁.comp_homeomorph (G i).chartCLE.symm.toHomeomorph
  have hFourier₂ : HasCompactSupport (J₂ ∘ (G i).chartInv) := by
    rw [← hInv]
    exact hc₂.comp_homeomorph (G i).chartCLE.symm.toHomeomorph
  have hTest (p : ℝ × ℝ) :
      (J₁ ∘ (G i).chartInv) ((G i).chart (-p)) * (J₂ ∘ (G i).chartInv) ((G i).chart p) =
        (φ p : ℂ) := by simpa only [Function.comp_apply, GMT20Parameters.chartInv_chart] using hRead p
  have hCont : Continuous (fun p : ℝ × ℝ => (φ p : ℂ)) :=
    Complex.continuous_ofReal.comp hφ.continuous
  have hCompact : HasCompactSupport (fun p : ℝ × ℝ => (φ p : ℂ)) := by
    apply hc.mono
    intro p hp hz
    exact hp (by simp [hz])
  have hFull := hPrefix i g (hg.trans_le hs) (hVac i g hg).1 (hVac i g hg).2 w w
    (J₁ ∘ (G i).chartInv) (J₂ ∘ (G i).chartInv) hFourier₁ hFourier₂
  change ∀ p, (J₁ ∘ (G i).chartInv) ((packet7C3Parameters (packet7C3SelectedChart P i)).chart (-p)) *
      (J₂ ∘ (G i).chartInv) ((packet7C3Parameters (packet7C3SelectedChart P i)).chart p) =
        (φ p : ℂ) at hTest
  dsimp only at hFull
  rw [funext hTest] at hFull
  have hZeroComplex : (φ 0 : ℂ) = 0 := Complex.ofReal_eq_zero.mpr hZero
  have hP := hFull hCont hCompact ((hTest 0).trans hZeroComplex) (∫ p, φ p • uv i w g p) hUV
  have hPartial := tendsto_finsetSum (Finset.range H) fun j _ => (hShell j).comp hVal
  apply (tendsto_comp_val_Ici_atTop (a := (1 : ℝ))).mp
  refine ((hP H).sub hPartial).congr fun L => ?_
  exact add_sub_cancel_left _ _

/-- On the selected family the real Ward clause uses the same signed
tested shell limits as the complex terminal clause. The full prefix limit
identifies their sum with the calibrated Ward expression. -/
theorem packet8_shortLagRealWard_of_selectedPrefix_and_shellLimits
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s₀ : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s₀ b)
    (i₀ : W.weights × DressedSourceParameter s₀.val b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ d > 0, ∀ {R s : ℝ}, s ≤ d →
    let I := W.weights × DressedSourceParameter s₀.val b
    let D := packet7C3SelectedChart P
    let G i := packet7C3Parameters (D i)
    ∀ (uv A : I → ℤˣ → ℂ → (ℝ × ℝ) → ℂ) (S : I → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ),
    (∀ i w (φ : (ℝ × ℝ) → ℝ), Continuous φ → HasCompactSupport φ →
      let χ : ℝ := ((w : ℤˣ) : ℤ)
      ∀ g, (∫ p, φ p • (A i w g p * (star (canonicalWardSymbol χ p) / canonicalWardSymbol χ p))) =
        packet7C3WardTestedPlaneValue (D i) ((G i).toWard 0) w w (fun p => (φ p : ℂ)) g) →
    (∀ i (g : ℝ), |g| < s →
      (∀ k, ‖nativeStepRatio (D i) (g : ℂ) k‖ < 1) ∧
      (∀ k, ∀ᶠ L : ℝ in atTop, nativeReceivingVacuum (D i) (g : ℂ) L k ≠ 0)) →
    (∀ i w (g : ℝ), |g| < s → ∀ (φ : (ℝ × ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball (0 : ℝ × ℝ) R \ {0} →
      ∀ (J₁ J₂ : (ℝ × ℝ) → ℂ), ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ →
        HasCompactSupport J₁ → HasCompactSupport J₂ → tsupport J₂ ⊆ ball 0 R \ {0} →
        (∀ p, J₁ (-p) * J₂ p = (φ p : ℂ)) →
        let a₁ L := packet7C3WardPeriodizedFourier (D i) L (J₁ ∘ (G i).chartInv)
        let a₂ L := packet7C3WardPeriodizedFourier (D i) L (J₂ ∘ (G i).chartInv)
        (Tendsto (fun L : Ici (1 : ℝ) => limUnder atTop fun N : ℕ =>
          scalarPart (packet7C3WardZeroStopWeights (D i) g L.val N w w
            (J₁ ∘ (G i).chartInv) (J₂ ∘ (G i).chartInv)).1.mixedLog)
          atTop (𝓝 (∫ p, φ p • uv i w g p))) ∧
        (∀ j, Tendsto (fun L : ℝ => packet7C3WardTestedShellScalar (D i) g L w w (a₁ L) (a₂ L) j)
          atTop (𝓝 (∫ p, φ p • S i w g j p))) ∧
        ∃ M : ℝ, ∀ H, ∀ᶠ L : ℝ in atTop,
          ‖packet7C3WardTestedTerminalScalar (D i) g L w w (a₁ L) (a₂ L) H‖ ≤ M * decay (1/2)^H) →
    Packet8ShortLagRealWard R s uv A S := by
  obtain ⟨d, hd, hStops⟩ := selectedWardTerminal_volume_of_prefix_and_shellLimits P i₀ ε hε hsmall
  refine ⟨d, hd, ?_⟩
  intro R s hs I D G uv A S hWard hVac hLimits
  apply packet8_shortLagRealWard_of_fixedStopVolumes D (fun i => (G i).toWard 0) uv A S hWard
  intro i w g hg φ hφ hc hPunctured J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead G' a₁ a₂ T value
  obtain ⟨hUV, hShell, M, hPrice⟩ :=
    hLimits i w g hg φ hφ hc hPunctured J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hSupp hRead
  have hZero : φ 0 = 0 := by
    by_contra hne
    exact (hPunctured (subset_tsupport φ hne)).2 (Set.mem_singleton 0)
  have hVolume := hStops hs uv S hVac i w g hg φ hφ hc hZero J₁ J₂ hJ₁ hJ₂ hc₁ hc₂ hRead hUV hShell
  refine ⟨fun H => ?_, M, hPrice⟩
  exact (tendsto_comp_val_Ici_atTop (a := (1 : ℝ)) (f := fun L => T L H)).mpr (hVolume H)

end TiltedIsing.Impl.RG.Weak51
