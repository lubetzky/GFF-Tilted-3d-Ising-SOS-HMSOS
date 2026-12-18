-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit
import TiltedIsing.Impl.RG.RouteBSelectedOrderVariation
import all TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestBounds

/-! # Period convergence of the physical tested logarithmic orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The fixed-period physical order at the period's ratio and prepared words. -/
@[expose] noncomputable def routeBMarkedTestedPeriodOrder
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (z : ℝ → ℂ) (V : ℝ → SelectedPlaneWords) (L : ℝ) (n : ℕ) : ℂ :=
  ∑' o : {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = n},
    ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o.val x ∂[ContinuousLinearMap.mul ℝ ℂ;
      packet9MarkedPeriodOccurrence D anchor j z L (V L) o.val]

/-- The plane counterpart of one physical order, evaluated on the actual
limiting prepared words at the native ratio. -/
@[expose] noncomputable def routeBMarkedTestedPlaneOrder
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (Y : SelectedPlaneWords) (n : ℕ) : ℂ :=
  ∑' o : {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = n},
    ∫ᵛ x, (if o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
      packet9MarkedPlaneTest D anchor J o.val.1 x else 0) ∂[ContinuousLinearMap.mul ℝ ℂ;
      packet9MarkedPlaneOccurrence D g anchor j Y o.val]

/-- A common variation price gives the period limit on each physical
logarithmic order, with one summable bound on those orders along the tail. -/
theorem routeB_markedTestedPeriodOrders_tendsto_of_variation
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {band : ℝ}
    (hJ : Packet9FourierSupportedIn band J) (j : ℕ) (z : ℝ → ℂ)
    (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords)
    (p : Packet9MarkedOccurrence m → ℝ≥0∞) (hp : (∑' o, p o) ≠ ⊤) :
    let A L (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence D anchor j z L (V L) o
    let B (o : Packet9MarkedOccurrence m) := packet9MarkedPlaneOccurrence D g anchor j Y o
    (∀ᶠ L in atTop, ∀ o, (A L o).variation univ ≤ p o) →
    (∀ o, (B o).variation univ ≤ p o) →
    (∀ o, Tendsto (fun L => VectorMeasure.etvDist (A L o) (B o)) atTop (𝓝 0)) →
    ∃ bound : ℕ → ℝ, Summable bound ∧
      (∀ᶠ L in atTop, ∀ n, ‖routeBMarkedTestedPeriodOrder D anchor J j z V L n‖ ≤ bound n) ∧
      ∀ n, Tendsto (fun L => routeBMarkedTestedPeriodOrder D anchor J j z V L n) atTop
        (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n)) := by
  intro A B hA hB hVar
  let test₀ (o : Packet9MarkedOccurrence m) (x : Pos 0 m) :=
    if o.2.1 = packet9MarkedChiralityColour ∘ o.1 then packet9MarkedPlaneTest D anchor J o.1 x else 0
  obtain ⟨C, hC, hTests⟩ := packet9MarkedPeriodTest_eventually_bounded_measurable D anchor J hJ
  have hT (o : Packet9MarkedOccurrence m) (x : Pos 0 m) :
      Tendsto (fun L => packet9MarkedOccurrenceTest D anchor J L o x) atTop (𝓝 (test₀ o x)) := by
    by_cases h : o.2.1 = packet9MarkedChiralityColour ∘ o.1
    · simpa only [packet9MarkedOccurrenceTest, test₀, ite_eq_left h] using
        packet9MarkedPeriodTest_tendsto D anchor J o.1
          (fun i => markedProfileFourier_compact hJ i (o.1 i)) x
    · simp only [packet9MarkedOccurrenceTest, test₀, ite_eq_right h]
      exact tendsto_const_nhds
  exact ⟨_, routeB_testedOrderSums_tendsto_of_variation
    (fun o : Packet9MarkedOccurrence m => o.2.2.1.r + 1) A B
    (packet9MarkedOccurrenceTest D anchor J) test₀ hC
    (hTests.mono fun L hL => packet9MarkedOccurrenceTest_bounded_measurable D anchor J L C hC hL)
    hT p hp hA hB hVar⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
