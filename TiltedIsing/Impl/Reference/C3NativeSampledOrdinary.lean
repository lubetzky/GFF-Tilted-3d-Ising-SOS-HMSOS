-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.Reference.C3QuarticQuarterTurnFlow
public import TiltedIsing.Impl.Reference.C3QuarticTerminalNormalization
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.C3AntiperiodizationCalibration
import TiltedIsing.Impl.Reference.GMT17PureLocalBeta

/-! # The concrete ordinary native/sampled comparison -/

@[expose] public section

open Filter Metric MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG
open TiltedIsing.Impl.Grassmann

/-- The chirality attached to an ordinary sampled field label, in GMT20's
unit convention. -/
@[expose] def packet7C3OrdinaryChirality (a : Fin 4) : ℤˣ :=
  if infraredLabelFlavor a = 0 then 1 else -1

/-- The finite-mode antiperiodization in the native C.3 Grassmann algebra.
It uses the oriented chirality, native interleaved colour, per-leg colour
sign, and ordered-word Fourier normalization of the C.3 readout. -/
@[expose] noncomputable def packet7C3AntiperiodizeOrdinary
    (G : AdaptedInfraredCutoffData) (L : ℝ) (K : JetKernel G.shell.p) :
    TwoBlock.Alg (irDim (packet7InitialRadius G) L) :=
  packet7C3CalibratedAntiperiodization G L K

/-- The prescribed native history is computed from the selected chart's
actual torus potential and its limiting kinetic ratio. The quartic is the
same `packet7C3ComplexQuartic` used by the R0 restart. -/
@[expose] noncomputable def packet7C3NativeOrdinaryHistory
    (G : AdaptedInfraredCutoffData) (g : ℂ) : JetKernelPrescribedHistory :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
  let z k := P.scalarRatio (limitLocalValues c (V k))
  ⟨fun k => ⟨0, 0, packet7C3ComplexQuartic G k g⟩,
    fun k => 1 + z (k + 1)⟩

/-- At depth `j`, compare the actual native torus shell input with the
antiperiodization of `JetKernelIntegration.flowInput` from the selected
ordinary seed and native history. The only free analytic object is the
labelled norm; the native potential, sampled seed, history, finite-mode
map, and quartic guard are fixed by the selected C.3 chart. -/
@[expose] def NativeSampledAtOrdinary
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (labelledNorm : (L : ℝ) →
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) → ℝ)
    (R ε : ℝ) (j : ℕ) : Prop :=
  0 < R ∧ 0 < ε ∧
    ∀ g : ℂ, g ∈ ball (0 : ℂ) R →
      (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
        let P := packet7C3Parameters G
        let c := packet7InitialRadius G
        let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
        let z k := P.scalarRatio (limitLocalValues c (V k))
        let H := packet7C3NativeOrdinaryHistory G g
        let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
        let K := sourceRGIntegration G (criticalComplexShells G z true)
        Tendsto (fun L : ℝ => labelledNorm L
          (gmt20NativeShellInput P c L (z j) (V j L) -
            packet7C3AntiperiodizeOrdinary G L
              (@JetKernelIntegration.flowInput (jetF54SamplingKernel G) _
                K G.shell H I j))) atTop (𝓝 0)

/-- Required property of the labelled norm: convergence in it must control
the two signed finite-volume readouts used by the native successor lemma,
and must transfer all local values at the incoming native stop. This is a
separate premise of every use of `NativeSampledAtOrdinary`, so the zero
seminorm cannot satisfy the comparison vacuously. -/
@[expose] def Packet7C3OrdinaryNormControlsReadouts
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (labelledNorm : (L : ℝ) →
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) → ℝ)
    (R ε : ℝ) : Prop :=
  ∀ g : ℂ, g ∈ ball (0 : ℂ) R → ∀ j : ℕ,
    (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      let z k := P.scalarRatio (limitLocalValues c (V k))
      let H := packet7C3NativeOrdinaryHistory G g
      let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
      let K := sourceRGIntegration G (criticalComplexShells G z true)
      let ζ := 1 + z (j + 1)
      let d := linearDispersion G.shell 0 (jetMomentumBasis 0)
      let B := jetFlowLocalEncode
        (jetFlowBetaFromWithSampling K G.shell H I j)
      (Tendsto (fun L : ℝ => labelledNorm L
          (gmt20NativeShellInput P c L (z j) (V j L) -
            packet7C3AntiperiodizeOrdinary G L
              (@JetKernelIntegration.flowInput (jetF54SamplingKernel G) _
                K G.shell H I j))) atTop (𝓝 0) →
        LocalValuesConverge c (V j) ∧
        Tendsto (fun L : ℝ =>
          ((finiteLocalValues c L
            (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L))).grad 1).2)
          atTop (𝓝 (-(P.sqrtDisc : ℂ) * (ζ * B.2.1 0 0 / d))) ∧
        Tendsto (fun L : ℝ => quarticKernel c L
          (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L)))
          atTop (𝓝 (ζ ^ 2 * B.2.2)))

/-! `NativeSampledAtOrdinary` plus the explicit norm control supplies the
volume limits used by the existing native successor theorem. -/
theorem packet7C3NativeOrdinaryReadouts_of_nativeSampledAt
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (labelledNorm : (L : ℝ) →
      TwoBlock.Alg (irDim (packet7InitialRadius G) L) → ℝ)
    (R ε : ℝ)
    (hControls : Packet7C3OrdinaryNormControlsReadouts G ν labelledNorm R ε)
    (hSampled : ∀ j, NativeSampledAtOrdinary G ν labelledNorm R ε j) :
    ∀ (g : ℂ), g ∈ ball (0 : ℂ) R → ∀ j : ℕ,
      (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
        let P := packet7C3Parameters G
        let c := packet7InitialRadius G
        let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
        let z k := P.scalarRatio (limitLocalValues c (V k))
        let H := packet7C3NativeOrdinaryHistory G g
        let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
        let K := sourceRGIntegration G (criticalComplexShells G z true)
        let ζ := 1 + z (j + 1)
        let d := linearDispersion G.shell 0 (jetMomentumBasis 0)
        let B := jetFlowLocalEncode
          (jetFlowBetaFromWithSampling K G.shell H I j)
        LocalValuesConverge c (V j) ∧
        Tendsto (fun L : ℝ =>
          ((finiteLocalValues c L
            (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L))).grad 1).2)
          atTop (𝓝 (-(P.sqrtDisc : ℂ) * (ζ * B.2.1 0 0 / d))) ∧
        Tendsto (fun L => quarticKernel c L
          (V (j + 1) L - gmt20NativeShellInput P c L (z j) (V j L)))
          atTop (𝓝 (ζ ^ 2 * B.2.2)) := by
  intro g hg j hprefix
  have hlim := (hSampled j).2.2 g hg hprefix
  apply hControls g hg j hprefix
  simpa only [packet7C3NativeOrdinaryHistory] using hlim

/-- The positive-depth one-integration identity for T3. After
antiperiodizing the sampled output on the selected chart's finite
antiperiodic modes, the result is the native C.3 torus recursion. The
finite-mode map retains each Taylor degree, the scalar normalization in
`flowOutput`, and the native shell covariance. -/
@[expose] def Packet7C3PlaneStepSamplingIdentity
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (R ε : ℝ) : Prop :=
  ∀ g : ℂ, g ∈ ball (0 : ℂ) R → ∀ j : ℕ,
    (∀ k ≤ j, ‖packet7C3ComplexQuartic G k g‖ ≤ ε) →
      let P := packet7C3Parameters G
      let c := packet7InitialRadius G
      let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
      let z k := P.scalarRatio (limitLocalValues c (V k))
      let H := packet7C3NativeOrdinaryHistory G g
      let I := packet7C3SampledOrdinarySeed G ν (1 + z 0)
      let K := sourceRGIntegration G (criticalComplexShells G z true)
      ∀ L : ℝ,
        packet7C3AntiperiodizeOrdinary G L
          (@JetKernelIntegration.flowOutput (jetF54SamplingKernel G) _
            K G.shell H I j) =
          (V (j + 1) L)

end TiltedIsing.Impl.Reference
