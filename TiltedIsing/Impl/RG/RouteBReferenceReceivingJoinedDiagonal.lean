-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingDiagonal
import TiltedIsing.Impl.RG.RouteBReferenceSelectedMixedPositive

/-! # Apply the signed receiving probes to the sampled diagonal -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock Weak51 Weak51.FiniteWindow.TwoRun

/-- The joined receiving probes use the two fixed column weights.
Calibrating them against the tested chirality gives the sampled diagonal. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_joinedProbeLimits
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (e : Fin 3) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let X := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
    let d := nativeDivisor D g (j+1)
    let P := packet7C3Parameters D
    let R := packet7InitialRadius D
    let S (v : ℤˣ) := gmt20NativeSourcePotential P packet7C3UVProfile R packet7Gaussian g v v
    let self (v : ℤˣ) (T : ℝ) :=
      nativeOutgoingProbe D g w T (j+1) (nativeSelfContraction D g T j (S v j T))
    let x (v : ℤˣ) := -c e (referenceLatticeOrientedFlavor D (if v = 1 then 0 else 1)) /
      packet9InitialDensity D g v
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    q₀ ≠ 0 → d ≠ 0 → X.sourceCarry 0 (0,e) i i = c e i →
    Tendsto (fun T => nativeFiniteDensity D g w T j) atTop (𝓝 (packet7C3ComplexDensity D g j w)) →
    Tendsto (fun T => nativeOutgoingProbe D g w T j (S (-w) j T)) atTop (𝓝 0) →
    Tendsto (fun T => nativeFiniteDensity D g w T (j+1)) atTop (𝓝 (packet7C3ComplexDensity D g (j+1) w)) →
    Tendsto (fun T => nativeOutgoingProbe D g w T (j+1) (S (-w) (j+1) T)) atTop (𝓝 0) →
    (∀ᶠ T : ℝ in atTop,
      (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile R packet7Gaussian g T N) ≠ 0) ∧
      (∀ k < j, nativeReceivingVacuum D g T k ≠ 0) ∧
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g T j)
        (substitute (nativePositionTorusTrackTarget D g w 0 j T 0)) n)‖)) →
    PhysicalT2SourceCovariant (physicalKernelChart A false).p (X.sourcePrepared j) →
    SourceLaw (fun u => X.sourcePrepared j [u.1]) →
    ∀ {κ ρ σ c₁ cΓ : ℝ}, JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ →
    σ ≤ 1 → 0 < ρ → Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    ∀ (J B : JetKernel D.shell.p), X.sourcePrepared j [] = B.value →
    B.FiniteAt κ ρ σ → (c₁ / cΓ) * (B.normAt κ ρ σ).toReal ≤ 1/2 →
    (Summable fun v : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 v * ‖X.sourcePrepared j [(0,e)] v.1 v.2.1 v.2.2‖) →
    (∀ n a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x)) →
    Tendsto (fun T => (-(d * x (-1))) * self (-1) T + (-(d * x 1)) * self 1 T) atTop
      (𝓝 (wickFibreValue (X.paired j) (markedKernel J B) α 0 0)) →
    Tendsto (fun T => (-(d * x (-1))) * routeBNativeReceivingPositiveRead D g j w (-1) T +
      (-(d * x 1)) * routeBNativeReceivingPositiveRead D g j w 1 T) atTop
      (𝓝 (∑' n : ℕ, ((n+1).factorial : ℂ)⁻¹ * wickFibreValue (X.paired j)
        (markedKernel J B) α 0 (n+1))) →
    X.bilinearRead j (0,e) i i = c e i * (d * packet7C3Density D g (j+1) w) := by
  intro D X w q₀ d P R S self x α hRatio hq hd hCarry hIn hInOpp hOut hOutOpp hGuard hCov hLaw
    κ ρ σ c₁ cΓ G hs hρ hReserve J B hOrd hB hSmall hDisc hJ hUnary hPositive
  let ω := referenceLatticeOrientedFlavor D i
  let y := c e (referenceLatticeOrientedFlavor D (referenceLatticeFlavorSwap ω)) * d /
    packet7C3ComplexOutgoingDensity D g 0 (-w)
  have hCal (read : ℤˣ → ℂ) :
      (-(d * x (-1))) * read (-1) + (-(d * x 1)) * read 1 =
        (c e i * d / q₀) * read w + y * read (-w) := by
    simpa only [D, d, w, q₀, ω, x, y, Bool.false_eq_true, ite_false, ite_true,
      show (-1 : ℤˣ) ≠ 1 by decide] using routeB_mixedProbe_calibration D g j (c e) i read
  refine routeBRestoredInitialOrdinaryQuartic_diagonal_at_of_canonicalProbeLimits
    A b g c V hfin j e i y hRatio hq hd hCarry hIn hInOpp hOut hOutOpp hGuard
    hCov hLaw G hs hρ hReserve J B hOrd hB hSmall hDisc hJ ?_ ?_
  · exact hUnary.congr (fun T => hCal (fun v => self v T))
  · exact hPositive.congr (fun T => hCal (fun v => routeBNativeReceivingPositiveRead D g j w v T))

end TiltedIsing.Impl.RG.Packet3
