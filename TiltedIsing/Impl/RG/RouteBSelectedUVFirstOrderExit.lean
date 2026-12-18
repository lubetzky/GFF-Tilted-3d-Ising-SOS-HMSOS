-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVFirstIdentification
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-! # UV-first scalar identification with period-dependent ratios -/

public section

open Filter
open scoped SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At fixed period the dominated order sum reads the signed scalar at that
period's ratios. Its difference from the native-ratio scalar tends to zero
as the period tends to infinity. -/
theorem routeB_periodOrderSum_and_nativeDefect_of_movingRatioLogOrders
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (Z : ℕ → ℝ → ℂ) (periodOrder : ℝ → ℕ → ℂ) (bound : ℕ → ℝ)
    (hBound : Summable bound)
    (hZ : ∀ l ≤ j, Tendsto (Z l) atTop (𝓝 (nativeStepRatio D (g : ℂ) l))) {δ B : ℝ} :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let read (L : ℝ) := gmt20MixedDerivative (gmt20SignedShellScalar
      (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
        packet7Gaussian (g : ℂ) (fun l => Z l L) F j L)
    Packet9SignedShellUniformRatioBall D g J j δ B →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop,
        HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
      (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
      Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop (𝓝 (read L))) →
    (∀ᶠ L : ℝ in atTop, (∑' n, periodOrder L n) = read L ∧ ∀ n, ‖periodOrder L n‖ ≤ bound n) ∧
    Tendsto (fun L => packet9ShellScalarAt D g J j L - ∑' n, periodOrder L n) atTop (𝓝 0) := by
  intro F logOrder read hBall hFixed
  have hPeriod : ∀ᶠ L : ℝ in atTop,
      (∑' n, periodOrder L n) = read L ∧ ∀ n, ‖periodOrder L n‖ ≤ bound n := by
    filter_upwards [hFixed, eventually_gt_atTop (0 : ℝ)] with L hL hPos
    obtain ⟨hN, hOrderN, hShell⟩ := hL hPos
    have hDom := hN.mono fun _ h => h.2
    have hSum := tendsto_tsum_of_dominated_convergence hBound hOrderN hDom
    exact ⟨tendsto_nhds_unique (hSum.congr' (hN.mono fun _ h => h.1.tsum_eq)) hShell,
      fun n => le_of_tendsto (hOrderN n).norm (hDom.mono fun _ h => h n)⟩
  have hDiff : Tendsto (fun L => packet9ShellScalarAt D g J j L - read L) atTop (𝓝 0) :=
    packet9SignedShell_ratioDifference_tendsto_of_uniformBall D g J j Z hZ hBall
  exact ⟨hPeriod, hDiff.congr' (hPeriod.mono fun L h => congrArg (packet9ShellScalarAt D g J j L - ·) h.1.symm)⟩

/-- Identify the physical scalar against the tested occurrences of the
supplied receiving words. The fixed-period UV limit uses the ratios of that
period. The common order majorant survives cutoff removal and pays the period
limit, where the ratio comparison gives the native scalar. -/
theorem routeB_planeShell_eq_testedOccurrences_of_movingRatioLogOrders
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (j : ℕ) (U : SelectedPlaneWords) {m : ℕ}
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (Z : ℕ → ℝ → ℂ) (periodOrder : ℝ → ℕ → ℂ) (bound : ℕ → ℝ)
    (hBound : Summable bound)
    (hZ : ∀ l ≤ j, Tendsto (Z l) atTop (𝓝 (nativeStepRatio D (g : ℂ) l)))
    {δ B : ℝ} :
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let f := routeBTestedPlaneOccurrence D g j U a k
    let p (n : ℕ) := ∑' s : {s // s.2.r + 1 = n}, f s.val
    Packet9SignedShellUniformRatioBall D g J j δ B →
    Summable (fun s => ‖f s‖) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop,
        HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
      (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
      Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (g : ℂ) (fun l => Z l L) F j L)))) →
    (∀ n, Tendsto (fun L => periodOrder L n) atTop (𝓝 (p n))) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, f s)) ∧
      packet9PlaneShell D g J j = ∑' s, f s := by
  intro J F logOrder f p hBall hMass hFixed hOrder
  obtain ⟨hPeriod, hDiff⟩ := routeB_periodOrderSum_and_nativeDefect_of_movingRatioLogOrders
    D g j J Z periodOrder bound hBound hZ hBall hFixed
  have hGroup : (∑' n, p n) = ∑' s, f s :=
    (hMass.of_norm.hasSum.tsum_fiberwise (fun s => s.2.r + 1)).tsum_eq
  have hPlane := tendsto_tsum_of_dominated_convergence hBound hOrder (hPeriod.mono fun _ h => h.2)
  rw [hGroup] at hPlane
  have hResult : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, f s)) := by
    simpa only [sub_add_cancel, zero_add] using hDiff.add hPlane
  exact ⟨hResult, hResult.limUnder_eq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
