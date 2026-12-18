-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRowFamily
public import TiltedIsing.Impl.RG.WardAbsorbedDerivative
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import Mathlib.Tactic

@[expose] public section

open Filter
open scoped Topology
open TiltedIsing.Impl.Reference TwoBlock Packet7R1 GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

/-- The zero-source mixed derivative of the absorbed scalar shell is the
scalar readout used by the incoming Ward row. -/
theorem readIncoming_scalar_eq_absorbedMixedDerivative
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (V : ℂ → ℂ → Alg (irDim (packet7InitialRadius D) L))
    (A : ℂ → Alg (irDim (packet7InitialRadius D) L))
    (B M : Alg (irDim (packet7InitialRadius D) L))
    (hZero : V 0 0 = gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian (g : ℂ) j L)
    (hEven : ∀ s t, Packet9ReferenceEven (V s t))
    (hScalar : ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ s : ℂ in 𝓝 0, scalarPart (V s t) = 0)
    (hLeft : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt (fun s => V s t) (A t) 0)
    (hRight : HasDerivAt (V 0) B 0) (hMixed : HasDerivAt A M 0)
    (hVac : nativeReceivingVacuum D (g : ℂ) L j ≠ 0) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let z := nativeStepRatio D (g : ℂ) j
    let U (s t : ℂ) := gmt20NativeShellInput P c L z (V s t)
    let Y (s t : ℂ) := partialWick (P.shellCovariance c L j z) (expTrunc (substitute (U s t)))
    deriv (fun t => deriv (fun s =>
      Complex.log (scalarPart (Y s t) / scalarPart (Y 0 0)) - scalarPart (U s t)) 0) 0 =
      scalarPart (read D g L false j (A 0) B M) := by
  simpa only [read, Bool.false_eq_true, ite_false] using
    (TiltedIsing.Impl.RG.Weak51.packet8WardAbsorbed_derivatives_of_incoming
      D (g : ℂ) L j V A B M hZero hEven hScalar hLeft hRight hMixed hVac).2.2.2

/-- An eventual finite-cutoff stem bound passes through the UV mark limit,
assuming continuity of the finite stem. -/
theorem norm_stem_uvLimit_of_eventually_finiteCutoffBound
    (D : AdaptedInfraredCutoffData) (g L : ℝ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ)
    (b : Bool) (n : ℕ) (B : ℝ)
    (hLimit : Tendsto
      (fun N : ℤ =>
        (packet7C3WardUVWeight D (g : ℂ) L N ω₁ ω₂ a₁ a₂).normalizedMarks.2.2)
      atTop
      (𝓝 (packet7C3UVMarkLimit (fun N : ℤ =>
        (packet7C3WardUVWeight D (g : ℂ) L N ω₁ ω₂ a₁ a₂).normalizedMarks.2.2))))
    (hCont : Continuous (fun z : Field D L => stem D g L b n 0 z))
    (hBound : ∀ᶠ N : ℤ in atTop,
      (‖stem D g L b n 0
        (packet7C3WardUVWeight D (g : ℂ) L N ω₁ ω₂ a₁ a₂).normalizedMarks.2.2‖ ≤ B)) :
    ‖stem D g L b n 0
      (packet7C3WardAbsorbedMarks D g L ω₁ ω₂ a₁ a₂ 0).2.2‖ ≤ B := by
  have hStem : Tendsto
      (fun N : ℤ => stem D g L b n 0
        (packet7C3WardUVWeight D (g : ℂ) L N ω₁ ω₂ a₁ a₂).normalizedMarks.2.2)
      atTop
      (𝓝 (stem D g L b n 0
        (packet7C3UVMarkLimit (fun N : ℤ =>
          (packet7C3WardUVWeight D (g : ℂ) L N ω₁ ω₂ a₁ a₂).normalizedMarks.2.2)))) :=
    (hCont.tendsto _).comp hLimit
  have hNorm := hStem.norm
  have hle : ∀ᶠ N : ℤ in atTop,
      ‖stem D g L b n 0
        (packet7C3WardUVWeight D (g : ℂ) L N ω₁ ω₂ a₁ a₂).normalizedMarks.2.2‖ ≤ B := hBound
  simpa only [packet7C3WardAbsorbedMarks] using le_of_tendsto hNorm hle

end TiltedIsing.Impl.RG.Weak51.WardMerger
