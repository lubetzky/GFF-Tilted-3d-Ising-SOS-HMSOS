-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalWindowLogOrderSum
import TiltedIsing.Impl.RG.RouteBSelectedOrderVariation

/-! # The cutoff limit on each physical logarithmic order -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Variation convergence of the physical occurrences passes to each
logarithmic order separately. The summable bound uses the common occurrence
price, so it also bounds the fixed-period limits uniformly in the period. -/
theorem routeB_logOrderCutoffLimits_of_occurrenceVariation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    {I : Type*} (order : I → ℕ) (p : I → ℝ≥0∞) (hp : (∑' o, p o) ≠ ⊤)
    (C : ℝ) (hC : 0 ≤ C) (test : ℝ → I → Pos 0 m → ℂ)
    (row : (L : ℝ) → 0 < L → ℕ → I → VM 0 m) (period : ℝ → I → VM 0 m) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Fibre (n : ℕ) := {o // order o = n}
    let periodOrder (L : ℝ) (n : ℕ) :=
      ∑' o : Fibre n, ∫ᵛ x, test L o.val x ∂[B; period L o.val]
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ o, Measurable (test L o) ∧ ∀ x, ‖test L o x‖ ≤ C) ∧
      (∀ o, (period L o).variation univ ≤ p o) ∧
      (∀ᶠ N in atTop, (∀ o, (row L hL N o).variation univ ≤ p o) ∧
        ∀ n, logOrder L hL N n =
          ∑' o : Fibre n, ∫ᵛ x, test L o.val x ∂[B; row L hL N o.val]) ∧
      ∀ o, Tendsto (fun N => VectorMeasure.etvDist (row L hL N o) (period L o)) atTop (𝓝 0)) →
    ∃ bound : ℕ → ℝ, Summable bound ∧
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        (∀ᶠ N in atTop, ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
        (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
        ∀ n, ‖periodOrder L n‖ ≤ bound n := by
  intro F logOrder B Fibre periodOrder hRows
  let bound (n : ℕ) := ∑' o : Fibre n, (C * ‖B‖) * (p o.val).toReal
  refine ⟨bound, (((ENNReal.summable_toReal hp).mul_left (C * ‖B‖)).hasSum.tsum_fiberwise order).summable, ?_⟩
  filter_upwards [hRows] with L hL hPos
  obtain ⟨hTest, hPeriod, hCut, hVar⟩ := hL hPos
  obtain ⟨_, hBound, hLim⟩ := routeB_testedOrderSums_tendsto_of_variation
    order (row L hPos) (period L) (fun _ => test L) (test L) hC
    (Eventually.of_forall fun _ => hTest) (fun _ _ => tendsto_const_nhds)
    p hp (hCut.mono fun _ h => h.1) hPeriod hVar
  have hOrder (n : ℕ) :
      Tendsto (fun N => logOrder L hPos N n) atTop (𝓝 (periodOrder L n)) :=
    (hLim n).congr' (hCut.mono fun N h => (h.2 n).symm)
  refine ⟨?_, hOrder, fun n => le_of_tendsto (hOrder n).norm ?_⟩
  · filter_upwards [hBound,hCut] with N hN hRead n
    simpa only [hRead.2 n] using hN n
  · filter_upwards [hBound,hCut] with N hN hRead
    simpa only [hRead.2 n] using hN n

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
