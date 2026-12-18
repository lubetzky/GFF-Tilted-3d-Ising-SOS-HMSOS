-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSummedDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceNativeMixedProbeSeries

/-! # The restored diagonal from the two incoming native chiralities -/

public section

open Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow.TwoRun

/-- The signed lattice limits use both native inputs at the same outgoing
test. The opposite chirality drops out of the complete native read only
after the carry, self-contraction and positive orders have been added. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_of_mixed_probe_limits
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
    let zeroTerm (v : ℤˣ) (L : ℝ) := nativeCarry D j g *
      nativeOutgoingProbe D g w L j (S v j L) + read L (nativeSelfContraction D g L j (S v j L))
    let positive (v : ℤˣ) (L : ℝ) := ∑' n : ℕ, read L (coeff (n+1)
      (markedStepLogSeries (partialWick (C L)) (B L) (J v L)))
    Tendsto (fun L => nativeFiniteDensity D g w L (j+1)) atTop
      (𝓝 (packet7C3ComplexDensity D g (j+1) w)) →
    Tendsto (fun L => read L (S (-w) (j+1) L)) atTop (𝓝 0) →
    (∀ᶠ L : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile
        R packet7Gaussian g L N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (C L) (B L) n)‖)) →
    Tendsto (fun L => ζ * zeroTerm w L + oppositeWeight * zeroTerm (-w) L) atTop
      (𝓝 (X.diagonalOrdinaryOrder j e i 0)) →
    Tendsto (fun L => ζ * positive w L + oppositeWeight * positive (-w) L) atTop
      (𝓝 (∑' n : ℕ, X.diagonalOrdinaryOrder j e i (n+1))) →
    HasSum (X.diagonalOrdinaryOrder j e i) (X.bilinearRead j e i i) →
    X.bilinearRead j e i i =
      c e.2 i * (nativeDivisor D g (j+1) * packet7C3Density D g (j+1) w) := by
  intro D X w q₀ R P S U C B J read ζ zeroTerm positive hDensity hOpposite hGuards hZero hPositive hX
  have hSum := hX.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hX.tsum_eq] at hSum
  have hLattice := hZero.add hPositive
  rw [hSum] at hLattice
  let scale := c e.2 i * nativeDivisor D g (j+1)
  have hNative := (hDensity.const_mul scale).add (hOpposite.const_mul oppositeWeight)
  rw [mul_zero, add_zero] at hNative
  have hSame : ∀ᶠ L in atTop,
      scale * nativeFiniteDensity D g w L (j+1) + oppositeWeight * read L (S (-w) (j+1) L) =
      (ζ * zeroTerm w L + oppositeWeight * zeroTerm (-w) L) +
        (ζ * positive w L + oppositeWeight * positive (-w) L) := by
    filter_upwards [hGuards] with L hL
    obtain ⟨hUV, hIR, hVac⟩ := hL
    have hMain := routeB_nativeFiniteDensity_eq_zero_add_positive_of_vacuumLog D g w L j hUV hIR hVac
    change nativeFiniteDensity D g w L (j+1) = q₀⁻¹ * (zeroTerm w L + positive w L) at hMain
    have hOther := (routeB_nativeOutgoingProbe_eq_carry_add_self_add_positive_of_vacuumLog
      D g (-w) w L j hUV hIR hVac).tsum_eq
    change positive (-w) L = read L (S (-w) (j+1) L) - zeroTerm (-w) L at hOther
    rw [hMain, hOther]
    unfold ζ scale
    ring
  simpa only [scale, packet7C3ComplexDensity_real, mul_assoc] using
    tendsto_nhds_unique hLattice (hNative.congr' hSame)

end TiltedIsing.Impl.RG.Packet3
