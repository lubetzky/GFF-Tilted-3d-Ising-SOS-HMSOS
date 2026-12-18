-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUVFirstIdentification
public import TiltedIsing.Impl.RG.FiniteWindowEventualViaUV
import Mathlib.Analysis.Normed.Group.Tannery

/-! # UV-first logarithmic identification with a vanishing scalar defect -/

public section

open Filter
open scoped SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The logarithmic read gives the cutoff limit of the physical scalar.
The successive limit of the defect transfers the period limit to the native scalar. -/
theorem packet9RouteB_nativeScalar_tendsto_of_logOrderLimits_and_uvFirstDefect
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (periodOrder : ℝ → ℕ → ℂ) (uvBound : ℕ → ℝ) (hUVBound : Summable uvBound)
    (value : ℂ) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let physical (L : ℝ) (hL : 0 < L) (N : ℕ) :=
      gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop, HasSum (logOrder L hL N) (physical L hL N) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ uvBound n) ∧
      ∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) →
    ViaUVEventually (fun L hL N => packet9ShellScalarAt D g J j L - physical L hL N) 0 →
    Tendsto (fun L => ∑' n, periodOrder L n) atTop (𝓝 value) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 value) := by
  intro F physical logOrder hFixed hDefect hPeriod
  let defect (L : ℝ) := if hL : 0 < L then
    fun N => packet9ShellScalarAt D g J j L - physical L hL N else fun _ => 0
  have hOuter : Tendsto (fun L => limUnder atTop (defect L)) atTop (𝓝 0) := hDefect.2
  have hDiff : Tendsto (fun L => packet9ShellScalarAt D g J j L - ∑' n, periodOrder L n)
      atTop (𝓝 0) := by
    apply hOuter.congr'
    filter_upwards [hFixed, eventually_gt_atTop (0 : ℝ)] with L hL hp
    obtain ⟨hN, hOrder⟩ := hL hp
    have hSum := tendsto_tsum_of_dominated_convergence hUVBound hOrder (hN.mono fun _ h => h.2)
    have hPhysical : Tendsto (physical L hp) atTop (𝓝 (∑' n, periodOrder L n)) :=
      hSum.congr' (hN.mono fun _ h => h.1.tsum_eq)
    have hCut : Tendsto (defect L) atTop
        (𝓝 (packet9ShellScalarAt D g J j L - ∑' n, periodOrder L n)) := by
      rw [show defect L = _ from dite_eq_left hp]
      exact tendsto_const_nhds.sub hPhysical
    exact hCut.limUnder_eq
  simpa only [sub_add_cancel, zero_add] using hDiff.add hPeriod

/-- The signed reference order expansion identifies the tested plane shell
under the two dominated limits and a vanishing UV-first physical–native defect. -/
theorem packet9RouteB_planeShell_eq_testedOccurrences_of_logOrderLimits_and_uvFirstDefect
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (j : ℕ) (U : SelectedPlaneWords) {m : ℕ}
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (periodOrder : ℝ → ℕ → ℂ) (uvBound planeBound : ℕ → ℝ)
    (hUVBound : Summable uvBound) (hPlaneBound : Summable planeBound) :
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let physical (L : ℝ) (hL : 0 < L) (N : ℕ) :=
      gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let Row := (Fin (m + 1) → Fin 3) ×
      SelectedPlaneShape (m := m + 1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let f := routeBTestedPlaneOccurrence D g j U a k
    let p (n : ℕ) := ∑' s : {s : Row // s.2.r + 1 = n}, f s.val
    Summable (fun s => ‖f s‖) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop, HasSum (logOrder L hL N) (physical L hL N) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ uvBound n) ∧
      ∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) →
    ViaUVEventually (fun L hL N => packet9ShellScalarAt D g J j L - physical L hL N) 0 →
    (∀ n, Tendsto (fun L => periodOrder L n) atTop (𝓝 (p n))) →
    (∀ᶠ L in atTop, ∀ n, ‖periodOrder L n‖ ≤ planeBound n) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, f s)) ∧
      packet9PlaneShell D g J j = ∑' s, f s := by
  intro J F physical logOrder Row f p hMass hFixed hDefect hOrder hBound
  have hGroup : (∑' n, p n) = ∑' s, f s :=
    (hMass.of_norm.hasSum.tsum_fiberwise (fun s : Row => s.2.r + 1)).tsum_eq
  have hPlane := tendsto_tsum_of_dominated_convergence hPlaneBound hOrder hBound
  rw [hGroup] at hPlane
  have hResult := packet9RouteB_nativeScalar_tendsto_of_logOrderLimits_and_uvFirstDefect
    D g j J periodOrder uvBound hUVBound (∑' s, f s) hFixed hDefect hPlane
  exact ⟨hResult, hResult.limUnder_eq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
