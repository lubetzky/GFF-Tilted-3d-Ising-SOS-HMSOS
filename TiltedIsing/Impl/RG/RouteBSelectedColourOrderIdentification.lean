-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedTestedRowIdentification
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum
import TiltedIsing.Impl.RG.SelectedTwoSourceHistorySum
import TiltedIsing.Impl.RG.MarkedBudgetFullReadout

/-! # The ordered colour comparison by logarithmic order -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- Comparing the two profile tests at every logarithmic order and ordered
colour pair gives the tested read of the restored state required by H₃(d). -/
theorem routeB_testedRowIdentification_of_colourOrderSums
    (D : AdaptedInfraredCutoffData) (g ρ : ℝ) (c : Fin 3 → Bool → ℂ)
    (Y : ℕ → SelectedPlaneWords) (V : State) :
    let R j := receiverWords D g c j (V j)
    let row (A : SelectedPlaneWords) j col o :=
      selectedP180PlaneOccurrenceTerm D g j A col (.inr 1) o
    (∀ j col, (∑' o : SelectedP180ShapeHistory, (row (Y j) j col o).variation univ) ≠ ⊤) →
    (∀ j col, (∑' o : SelectedP180ShapeHistory, (row (R j) j col o).variation univ) ≠ ⊤) →
    (∀ j col E, MeasurableSet E → HasSum (fun o => row (R j) j col o E)
      (V j 0 2 Fin.elim0 col E)) →
    (∀ (a : Profiles 2), (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j (col : Colour),
      let G (x : Pos 0 2) := ∫ z : ReferenceSamplingPlane,
        a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
      let read A (o : SelectedP180ShapeHistory) := ∫ᵛ x, G x ∂[Bmul; row A j col o]
      ∀ n, (∑' o : {o // o.1.r + 1 = n}, read (Y j) o.val) =
        ∑' o : {o // o.1.r + 1 = n}, read (R j) o.val) →
    RouteBTestedRowIdentification D g ρ Y V := by
  intro R row hPhys hRec hSet hOrder a ha j col
  let F (x : ReferenceSamplingPlane) := ∫ z : ReferenceSamplingPlane,
    a 0 (col 0) (z + x) * a 1 (col 1) z
  obtain ⟨hF, C, hC⟩ := pairKernel_bdd (a 0 (col 0)) (a 1 (col 1))
  let : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  let G := F ∘ displacement D
  have hG : Measurable G := hF.measurable.comp (measurable_displacement D)
  let μ := row (Y j) j col
  obtain ⟨_, _, _, _, _, _, _, hRead, _⟩ :=
    packet8_signedHistorySums_of_eventualMajorant (fun _ => μ) μ (fun o => (μ o).variation univ)
      (hPhys j col) (fun _ => le_rfl) (.of_forall fun _ _ => le_rfl)
      (fun _ => by simpa only [VectorMeasure.etvDist_self] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
  have hY := (hRead G hG C (fun x => hC (displacement D x))).summable
  have hR := receivingWord_hasSum_integral_of_setwise (row (R j) j col)
    (V j 0 2 Fin.elim0 col) (hRec j col) (hSet j col) G hG (fun x => hC (displacement D x))
  let order (o : SelectedP180ShapeHistory) := o.1.r + 1
  have hTotal := (hY.hasSum.tsum_fiberwise order).tsum_eq
  have hValue := (hR.tsum_fiberwise order).tsum_eq
  apply hY.hasSum_iff.mpr
  exact hTotal.symm.trans ((tsum_congr (hOrder a ha j col)).trans hValue)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
