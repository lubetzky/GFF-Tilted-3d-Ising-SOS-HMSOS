-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceWindowLogOrders
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
import Mathlib.Analysis.Normed.Group.Tannery

/-! # UV-first identification of the tested reference scalar by logarithmic order -/

public section

open Filter MeasureTheory
open scoped BigOperators SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The tested signed occurrence in the scalar comparison, retaining the source
colours, position anchor, and the physical area factor. -/
@[expose] noncomputable def routeBTestedPlaneOccurrence
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {m : ℕ} (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (s : (Fin (m + 1) → Fin 3) ×
      SelectedPlaneShape (m := m + 1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) : ℂ :=
  (-1 : ℂ) ^ (m + 1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
    ∫ᵛ x, (∫ z : PlaneContract.Plane, ∏ i,
      packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true
        (z + PlaneContract.physical D (x (.inr i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)]

/-- The signed finite-window order expansion identifies the tested sum with
the native plane shell once each fixed order converges under the common
absolute envelopes for the two successive limits. -/
theorem packet9RouteB_planeShell_eq_testedOccurrences_of_logOrderLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (j : ℕ) (U : SelectedPlaneWords) {m : ℕ}
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (periodOrder : ℝ → ℕ → ℂ) (uvBound planeBound : ℕ → ℝ)
    (hUVBound : Summable uvBound) (hPlaneBound : Summable planeBound) :
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D, L, hL, N⟩ g F j n)
    let Row := (Fin (m + 1) → Fin 3) ×
      SelectedPlaneShape (m := m + 1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let f := routeBTestedPlaneOccurrence D g j U a k
    let p (n : ℕ) := ∑' s : {s : Row // s.2.r + 1 = n}, f s.val
    Summable (fun s => ‖f s‖) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop,
        HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ uvBound n) ∧
      (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
      Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (packet9ShellScalarAt D g J j L))) →
    (∀ n, Tendsto (fun L => periodOrder L n) atTop (𝓝 (p n))) →
    (∀ᶠ L in atTop, ∀ n, ‖periodOrder L n‖ ≤ planeBound n) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, f s)) ∧
      packet9PlaneShell D g J j = ∑' s, f s := by
  intro J F logOrder Row f p hMass hFixed hOrder hBound
  have hRead : ∀ᶠ L : ℝ in atTop, (∑' n, periodOrder L n) = packet9ShellScalarAt D g J j L := by
    filter_upwards [hFixed, eventually_gt_atTop (0 : ℝ)] with L hL hPos
    obtain ⟨hN, hOrderN, hShell⟩ := hL hPos
    have hSum := tendsto_tsum_of_dominated_convergence hUVBound hOrderN
      (hN.mono fun _ h => h.2)
    have hEq := hN.mono fun _ h => h.1.tsum_eq
    exact tendsto_nhds_unique (hSum.congr' hEq) hShell
  have hPlane := tendsto_tsum_of_dominated_convergence hPlaneBound hOrder hBound
  have hGroup : (∑' n, p n) = ∑' s, f s :=
    (hMass.of_norm.hasSum.tsum_fiberwise (fun s : Row => s.2.r + 1)).tsum_eq
  rw [hGroup] at hPlane
  have hResult := hPlane.congr' hRead
  exact ⟨hResult, hResult.limUnder_eq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
