-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedDiagonal

/-! # The restored diagonal with separate unary and positive contractions -/

public section

open Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun

/-- Match the prescribed carry at each depth before joining the two
contracted parts of the restored diagonal. The mixed incoming source
still contributes to each contracted part. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_mixed_contraction_limits
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2)
    (oppositeWeight : ℂ) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let R := packet7InitialRadius D
    let P := packet7C3Parameters D
    let S (v : ℤˣ) := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g v v
    let U := gmt20NativePotential P packet7C3UVProfile R packet7Gaussian g
    let C (L : ℝ) := nativeReceivingCovariance D g L j
    let B (L : ℝ) := substitute (gmt20NativeShellInput P R L (nativeStepRatio D g j) (U j L))
    let J (v : ℤˣ) (L : ℝ) := substitute (rescaleEven (nativeDivisor D g j)⁻¹ (S v j L))
    let read (L : ℝ) := nativeOutgoingProbe D g w L (j+1)
    let ζ : ℂ := c e.2 i * nativeDivisor D g (j+1) / q₀
    let self (v : ℤˣ) (L : ℝ) := read L (nativeSelfContraction D g L j (S v j L))
    let positive (v : ℤˣ) (L : ℝ) := ∑' n : ℕ, read L (coeff (n+1)
      (markedStepLogSeries (partialWick (C L)) (B L) (J v L)))
    q₀ ≠ 0 →
    nativeDivisor D g (j+1) ≠ 0 →
    X.sourceCarry 0 e i i = c e.2 i →
    Tendsto (fun L => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) →
    Tendsto (fun L => nativeOutgoingProbe D g w L j (S (-w) j L)) atTop (𝓝 0) →
    Tendsto (fun L => nativeFiniteDensity D g w L (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w)) →
    Tendsto (fun L => read L (S (-w) (j+1) L)) atTop (𝓝 0) →
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
        R packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (C L) (B L) n)‖)) →
    Tendsto (fun L => ζ * self w L + oppositeWeight * self (-w) L) atTop
      (𝓝 (X.diagonalOrdinaryOrder j e i 0 - X.sourceCarry j e i i)) →
    Tendsto (fun L => ζ * positive w L + oppositeWeight * positive (-w) L) atTop
      (𝓝 (∑' n : ℕ, X.diagonalOrdinaryOrder j e i (n+1))) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    X.bilinearRead j e i i =
      c e.2 i * (nativeDivisor D g (j+1) * packet7C3Density D g (j+1) w) := by
  intro D X w q₀ R P S U C B J read ζ self positive hq hdiv hInitial hDensityIn hOppositeIn
    hDensity hOpposite hGuards hUnary hPositive hOrders
  have hCarry := routeBRestoredInitialOrdinaryQuartic_sourceCarry_tendsto_of_initialCarry
    A b g c V hfin j e i hq hdiv hInitial hDensityIn
  have hCarryOpposite := hOppositeIn.const_mul (oppositeWeight * nativeCarry D j g)
  rw [mul_zero] at hCarryOpposite
  have hSum := (hCarry.add hCarryOpposite).add hUnary
  rw [add_zero, add_sub_cancel] at hSum
  apply routeBRestoredInitialOrdinaryQuartic_diagonal_of_mixed_probe_limits
    A b g c V hfin j e i oppositeWeight hDensity hOpposite hGuards _ hPositive hOrders
  refine hSum.congr fun L => ?_
  change ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S w j L)) +
    (oppositeWeight * nativeCarry D j g * nativeOutgoingProbe D g w L j (S (-w) j L)) +
    (ζ * self w L + oppositeWeight * self (-w) L) = _
  change _ =
    ζ * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S w j L) + self w L) +
      oppositeWeight * (nativeCarry D j g * nativeOutgoingProbe D g w L j (S (-w) j L) +
        self (-w) L)
  ring

end TiltedIsing.Impl.RG.Packet3
