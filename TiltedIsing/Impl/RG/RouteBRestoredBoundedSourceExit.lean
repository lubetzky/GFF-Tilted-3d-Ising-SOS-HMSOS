-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
public import TiltedIsing.Impl.RG.RouteBSelectedUVFirstOrderExit
public import TiltedIsing.Impl.RG.RouteBPhysicalTestedPeriodOrders

/-! # The UV-first calibration exit on the localized receiver -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The localized receiver supplies the absolute tested sum at the selected
source order. The physical window data and signed period-order comparison
then identify the native plane shell on those same prepared words. -/
theorem routeB_restoredPlaneShell_eq_testedOccurrences_of_movingRatioLogOrders
    (D : AdaptedInfraredCutoffData) (g κ ρ C : ℝ) (j m : ℕ) (T Uord : State)
    (c : Fin 3 → Fin 2 → ℂ) (a : Fin (m + 1) → EdgeSourceProfiles) (k : ℕ+)
    (Z : ℕ → ℝ → ℂ) (periodOrder : ℝ → ℕ → ℂ) (bound : ℕ → ℝ)
    (hBound : Summable bound)
    (hZ : ∀ l ≤ j, Tendsto (Z l) atTop (𝓝 (nativeStepRatio D (g : ℂ) l)))
    (hLocalized : RouteBReceiverLocalizedAt D g κ ρ C (m + 1) T Uord j)
    {δ B : ℝ} :
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let tested := routeBTestedPlaneOccurrence D g j U a k
    Packet9SignedShellUniformRatioBall D g J j δ B →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop,
        HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
      (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
      Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian (g : ℂ) (fun l => Z l L) F j L)))) →
    (∀ n, Tendsto (fun L => periodOrder L n) atTop
      (𝓝 (∑' s : {s // s.2.r + 1 = n}, tested s.val))) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, tested s)) ∧
      packet9PlaneShell D g J j = ∑' s, tested s := by
  intro U J F logOrder tested hBall hFixed hUVFirstOrders
  have hMass : Summable (fun s => ‖tested s‖) :=
    ((hLocalized.2.2.2.2.2.1) m rfl a k).2
  exact routeB_planeShell_eq_testedOccurrences_of_movingRatioLogOrders
    D g c j U a k Z periodOrder bound hBound hZ hBall hMass hFixed hUVFirstOrders

/-- The physical cutoff and period passages leave a comparison of signed
plane fibres with the actual prepared words of the restored receiver. -/
theorem routeB_restoredPlaneShell_eq_testedOccurrences_of_physicalOrders_and_testedMass
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j m : ℕ) (T : State)
    (c : Fin 3 → Fin 2 → ℂ) (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+)
    (anchor : Fin (m+1)) (Z : ℕ → ℝ → ℂ) (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords)
    (bound : ℕ → ℝ) (hBound : Summable bound)
    (hZ : ∀ l ≤ j, Tendsto (Z l) atTop (𝓝 (nativeStepRatio D (g : ℂ) l)))
    {δ B : ℝ} :
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let shellRead (L : ℝ) (hL : 0 < L) (N : ℕ) :=
      gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z j) V
    let tested := routeBTestedPlaneOccurrence D g j U a k
    Summable (fun s => ‖tested s‖) →
    Packet9SignedShellUniformRatioBall D g J j δ B →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ᶠ N in atTop, HasSum (logOrder L hL N) (shellRead L hL N) ∧
        ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
      ∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (shellRead L hL) atTop (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Z J j L)))) →
    (∀ n, Tendsto (fun L => periodOrder L n) atTop
      (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n))) →
    (∀ n, routeBMarkedTestedPlaneOrder D g anchor J j Y n =
      ∑' s : {s // s.2.r + 1 = n}, tested s.val) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 (∑' s, tested s)) ∧
      packet9PlaneShell D g J j = ∑' s, tested s := by
  intro U J F shellRead logOrder periodOrder tested hMass hBall hFixed hCutShell hLimit hComparison
  have hUVFirstOrders (n : ℕ) : Tendsto (fun L => periodOrder L n) atTop
      (𝓝 (∑' s : {s // s.2.r + 1 = n}, tested s.val)) :=
    (hComparison n) ▸ hLimit n
  refine routeB_planeShell_eq_testedOccurrences_of_movingRatioLogOrders
    D g c j U a k Z periodOrder bound hBound hZ hBall hMass ?_ hUVFirstOrders
  filter_upwards [hFixed,hCutShell] with L hL hCut hPos
  exact ⟨(hL hPos).1,(hL hPos).2,hCut hPos⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
