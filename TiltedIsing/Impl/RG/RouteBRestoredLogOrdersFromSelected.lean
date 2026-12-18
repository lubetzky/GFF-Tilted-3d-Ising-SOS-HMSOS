-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRestoredBoundedSourceExit
public import TiltedIsing.Impl.RG.RouteBRestoredBoundedSourceTestMass
public import TiltedIsing.Impl.RG.RouteBSelectedPhysicalLogOrdersOnShortLag

/-! # Calibration on the selected physical orders and the restored receiver -/

public section

open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- The tested plane order is fixed by the two successive limits of the
physical window order. An explicit comparison with the restored receiver
can use any prepared plane table obtained from those same window reads. -/
theorem routeB_markedTestedPlaneOrder_eq_of_commonCutoffLimit
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ)
    (z z' : ℝ → ℂ) (V V' : ℝ → SelectedPlaneWords) (Y Y' : SelectedPlaneWords) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let periodOrder (L : ℝ) := routeBMarkedTestedPeriodOrder D anchor J j z V L n
    let periodOrder' (L : ℝ) := routeBMarkedTestedPeriodOrder D anchor J j z' V' L n
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      Tendsto (logOrder L hL) atTop (𝓝 (periodOrder L))) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      Tendsto (logOrder L hL) atTop (𝓝 (periodOrder' L))) →
    Tendsto periodOrder atTop (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n)) →
    Tendsto periodOrder' atTop (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y' n)) →
    routeBMarkedTestedPlaneOrder D g anchor J j Y n =
      routeBMarkedTestedPlaneOrder D g anchor J j Y' n := by
  intro F logOrder periodOrder periodOrder' hUV hUV' hPeriod hPeriod'
  apply tendsto_nhds_unique_of_eventuallyEq hPeriod hPeriod'
  filter_upwards [hUV, hUV', eventually_gt_atTop (0 : ℝ)] with L hL hL' hPos
  exact tendsto_nhds_unique (hL hPos) (hL' hPos)

/-- The selected physical producer fixes both successive limits. The
absolute tested sum and signed plane fibre comparison identify the shell
on the supplied receiver. -/
theorem routeB_restoredCalibration_on_member_of_physicalOrderComparison_and_testedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPeriod : P267RatioPeriodPassage P d Z) (hPhysical : RouteBPhysicalLogOrdersOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (j m : ℕ) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ) :
    let D := packet7C3SelectedChart P i
    let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let Y := (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
    let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
    Packet9FourierSupportedIn band J →
    Summable (fun s => ‖routeBTestedPlaneOccurrence D g j U a k s‖) →
    (∀ n, routeBMarkedTestedPlaneOrder D g anchor J j Y n =
      ∑' s : {s // s.2.r + 1 = n}, routeBTestedPlaneOccurrence D g j U a k s.val) →
    Tendsto (packet9ShellScalarAt D g J j) atTop
      (𝓝 (∑' s, routeBTestedPlaneOccurrence D g j U a k s)) ∧
    packet9PlaneShell D g J j = ∑' s, routeBTestedPlaneOccurrence D g j U a k s := by
  intro D J U Y anchor hJ hMass hComparison
  let hRead := hPhysical i g hg j (m+1) (Nat.succ_pos m)
  let V := hRead.choose
  obtain ⟨δ,B,hBall,bound,hBound,hFixed,hLimit⟩ := hRead.choose_spec.choose_spec J band hJ
  refine routeB_restoredPlaneShell_eq_testedOccurrences_of_physicalOrders_and_testedMass D g j m T
    c a k anchor (Z i g) V Y bound hBound (fun l _ => hPeriod i g hg l)
    hMass hBall ?_ ?_ hLimit hComparison
  · exact hFixed.mono fun _ h hL => ⟨(h hL).1,(h hL).2.1⟩
  · exact hFixed.mono fun _ h hL => (h hL).2.2

/-- On a single localized receiver at cap `M`, the physical order
comparison identifies the tested plane shell at every positive source
degree at most `M`. The absolute sum uses the prepared slice prices. -/
theorem routeB_boundedRestoredCalibration_on_member_of_physicalOrderComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPeriod : P267RatioPeriodPassage P d Z) (hPhysical : RouteBPhysicalLogOrdersOn P d Z) :
    ∃ K cap : ℝ, 0 < K ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
      (j M : ℕ) (κ A C : ℝ) (T Uord : State) (c : Fin 3 → Fin 2 → ℂ),
      let D := packet7C3SelectedChart P i
      0 ≤ κ → κ ≤ cap → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      0 ≤ C → K * (2 * (C * ‖g‖)) < 1 →
      RouteBReceiverLocalizedAt D g κ (2*A) C M T Uord j →
      ∀ m, m + 1 ≤ M → ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ),
        let J := fun i ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a i) k ω
        let U := routeBReceiverAlternated (prepared D g j (T j))
        let Y := (hPhysical i g hg j (m+1) (Nat.succ_pos m)).choose_spec.choose
        let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
        Packet9FourierSupportedIn band J →
        (∀ n, routeBMarkedTestedPlaneOrder D g anchor J j Y n =
          ∑' s : {s // s.2.r + 1 = n}, routeBTestedPlaneOccurrence D g j U a k s.val) →
        Tendsto (packet9ShellScalarAt D g J j) atTop
          (𝓝 (∑' s, routeBTestedPlaneOccurrence D g j U a k s)) ∧
        packet9PlaneShell D g J j = ∑' s, routeBTestedPlaneOccurrence D g j U a k s := by
  obtain ⟨K,cap,hK,hCap,hMass⟩ := routeB_receiverTestedMass_of_boundedLocalized P
  refine ⟨K,cap,hK,hCap,?_⟩
  intro i g hg j M κ A C T Uord c D hκ hκCap hA hWide hC hSmall hLocalized
    m hm a k band J U Y anchor hJ hComparison
  exact routeB_restoredCalibration_on_member_of_physicalOrderComparison_and_testedMass
    P d Z hPeriod hPhysical i g hg j m T c a k band
    hJ (hMass i g j M m κ A C T Uord hm hκ hκCap hA hWide hC hSmall hLocalized a k) hComparison

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
