-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioAnalytic
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import all TiltedIsing.Impl.RG.FiniteWindowSeedCoeffUVBridge
import Mathlib.Analysis.Complex.Schwarz

/-! # Outer period comparison for a moving incoming ratio schedule -/

public section

open Filter Metric TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- On a complex ball around the native ratio prefix, the selected mixed
shell has a period-independent tested bound with the guards for its analytic
readout. The radius and bound are fixed before the period. -/
@[expose] def Packet9SignedShellUniformRatioBall
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (δ B : ℝ) : Prop :=
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let z₀ (k : Fin (j + 1)) := nativeStepRatio D (g : ℂ) k
    let extend (w : Fin (j + 1) → ℂ) (k : ℕ) := w ⟨min k j, by omega⟩
    let read L w := gmt20MixedDerivative
      (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g (extend w) F j L)
    0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      AnalyticAt ℂ (fun t S => (basis _).coord S
        (gmt20SignedUVPotential Q packet7C3UVProfile c packet7Gaussian g F L t)) 0 ∧
      ∀ w ∈ ball z₀ δ, (∀ k, ‖w k‖ ≤ 1 / 2) ∧
        (∀ k ≤ j, scalarPart (integrate (Q.shellCovariance c L k (extend w k))
          (gmt20NativeShellInput Q c L (extend w k)
            (gmt20SignedPotential Q packet7C3UVProfile c packet7Gaussian g
              (extend w) F k L 0))) ≠ 0) ∧ ‖read L w‖ ≤ B

/-- The signed shell at cutoff-removed ratios has the same infinite-period
readout as the shell at native ratios if the tested scalar is bounded on one
guarded complex prefix ball independent of the period. -/
theorem packet9SignedShell_ratioDifference_tendsto_of_uniformBall
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (Z : ℕ → ℝ → ℂ)
    (hZ : ∀ k ≤ j, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    {δ B : ℝ} :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    Packet9SignedShellUniformRatioBall D g J j δ B →
    Tendsto (fun L => packet9ShellScalarAt D g J j L - gmt20MixedDerivative
      (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g
        (fun k => Z k L) F j L)) atTop (𝓝 0) := by
  intro c Q F hUniform
  let z₀ (k : Fin (j + 1)) := nativeStepRatio D (g : ℂ) k
  let extend (w : Fin (j + 1) → ℂ) (k : ℕ) := w ⟨min k j, by omega⟩
  let read L w := gmt20MixedDerivative
    (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g (extend w) F j L)
  obtain ⟨hδ, hUniform⟩ := hUniform
  let z (L : ℝ) (k : Fin (j+1)) := Z k L
  have hz : Tendsto z atTop (𝓝 z₀) :=
    tendsto_pi_nhds.mpr fun k => hZ k (Nat.le_of_lt_succ k.isLt)
  have hShell (L : ℝ) (h : ℕ → ℂ) :
      gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g
        (extend (fun k : Fin (j + 1) => h k)) F j L =
      gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g h F j L := by
    have he : (fun k : Fin (j + 1) => extend (fun a : Fin (j + 1) => h a) k) =
        fun k : Fin (j + 1) => h k := by
      funext k
      exact congrArg h (min_eq_left (Nat.le_of_lt_succ k.isLt))
    rw [← shellMap_signed Q c g L F (extend (fun k : Fin (j + 1) => h k)) j,
      ← shellMap_signed Q c g L F h j, he]
  have hRead₀ (L : ℝ) : read L z₀ = packet9ShellScalarAt D g J j L := by
    dsimp only [read, z₀, packet9ShellScalarAt, packet9ShellScalarFun]
    exact congrArg gmt20MixedDerivative (hShell L (nativeStepRatio D (g : ℂ)))
  have hRead (L : ℝ) : read L (z L) = gmt20MixedDerivative
      (gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian g (fun k => Z k L) F j L) :=
    congrArg gmt20MixedDerivative (hShell L (fun k => Z k L))
  simp_rw [← hRead₀, ← hRead]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (g := fun L => (2 * B / δ) * dist (z L) z₀)
    (.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [hUniform, hz.eventually_mem (ball_mem_nhds _ hδ)] with L hL hzL
    obtain ⟨hUV, hBall⟩ := hL
    have hDiff : DifferentiableOn ℂ (read L) (ball z₀ δ) := by
      intro w hw
      obtain ⟨hwRatio, hwVac, _⟩ := hBall w hw
      exact (packet9SignedShell_mixedDerivative_analyticAt_ratioPrefix Q c g L j F w
        hwRatio hUV hwVac).differentiableAt.differentiableWithinAt
    have hMaps : Set.MapsTo (read L) (ball z₀ δ) (closedBall (read L z₀) (2 * B)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by
        simpa only [two_mul] using add_le_add (hBall w hw).2.2 (hBall z₀ (mem_ball_self hδ)).2.2)
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball hDiff hMaps hzL
  · simpa only [mul_zero] using
      ((tendsto_iff_dist_tendsto_zero.mp hz).const_mul (2 * B / δ))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
