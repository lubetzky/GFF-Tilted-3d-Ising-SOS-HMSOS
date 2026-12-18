-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationReferenceExit
public import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun

/-! # The reference exit on the all-order run -/

public section

open Filter
open scoped BigOperators Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The signed allocation on the reference run and the UV-first order
comparison use the same prepared words and transported profiles. -/
theorem packet9RouteB_calibrationReferenceRead_of_movingRatioLogOrders
    (A₀ : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (j : ℕ) (U : SelectedPlaneWords) {m : ℕ}
    (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (Z : ℕ → ℝ → ℂ) (periodOrder : ℝ → ℕ → ℂ) (bound : ℕ → ℝ)
    (hBound : Summable bound) {δ B : ℝ} :
    let D := physicalNativeShellChart A₀
    let X := packet9RouteBReferenceAllOrderRun A₀ band g c V hfin
    (hZ : ∀ l ≤ j, Tendsto (Z l) atTop (𝓝 (nativeStepRatio D (g : ℂ) l))) →
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D, L, hL, N⟩ g F j n)
    let f := routeBTestedPlaneOccurrence D g j U a k
    let A := packet9LatticeProfiles a k
    (hBall : Packet9SignedShellUniformRatioBall D g J j δ B) →
    (hMass : Summable (fun s => ‖f s‖)) →
    (hSigned : HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
        ∏ i, A i (e i)) (∑' s, f s)) →
    (hFixed : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop,
        HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D, L, hL, N⟩ g F j)) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
      (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
      Tendsto (fun N => gmt20MixedDerivative (shell ⟨D, L, hL, N⟩ g F j)) atTop
        (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (g : ℂ) (fun l => Z l L) F j L)))) →
    (hUVFirstOrders : ∀ n, Tendsto (fun L : ℝ => periodOrder L n) atTop
      (𝓝 (∑' s : {s // s.2.r + 1 = n}, f s.val))) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, f s)) ∧
      packet9PlaneShell D g J j = ∑' s, f s ∧
      HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
        ((m + 1).factorial : ℂ) * (((lam ^ (m + 1))⁻¹ : ℝ) : ℂ) *
          (X.routeBAllOrderScale lam).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
            ∏ i, A i (e i)) (packet9PlaneShell D g J j) := by
  intro D X hZ
  exact packet9RouteB_referenceScalar_hasSum_of_movingRatioLogOrders
    D g c X j U a k hlam Z periodOrder bound hBound hZ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
