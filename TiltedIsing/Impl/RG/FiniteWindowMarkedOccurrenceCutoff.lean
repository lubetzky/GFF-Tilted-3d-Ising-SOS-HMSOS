-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit
import all TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit
import Mathlib.Tactic

/-! # Removing the cutoff in a signed marked occurrence sum -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The fixed-period cutoff limit preserves the signed occurrence sum when the original
window rows have a summable price. The product test is fixed during this limit. -/
theorem packet9MarkedCutoffFree_read_hasSum_of_windowOccurrences
    (D : AdaptedInfraredCutoffData) (g : ℝ) (Z : ℕ → ℝ → ℂ)
    {m : ℕ} (anchor : Fin m) (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (j : ℕ) (L : ℝ) (hL : 0 < L)
    (U : (Fin m → Bool) → ℕ → SelectedPlaneWords)
    (A : (Fin m → Bool) → SelectedPlaneWords)
    (price : Packet9MarkedOccurrence m → ℝ≥0∞) (hPrice : (∑' o, price o) ≠ ⊤)
    (C : ℝ) (hC : 0 ≤ C)
    (hTest : ∀ χ, Measurable (packet9MarkedPeriodTest D anchor J χ L) ∧
      ∀ x, ‖packet9MarkedPeriodTest D anchor J χ L x‖ ≤ C) :
    let w (M : ℕ) : Window := ⟨D, L, hL, M⟩
    let rows (M : ℕ) (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence D anchor j (fun _ => zAt (w M) g j) L (U o.1 M) o
    let period (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence D anchor j (Z j) L (A o.1) o
    let test := packet9MarkedOccurrenceTest D anchor J L
    let value (M : ℕ) := gmt20MixedDerivative
      (shell (w M) g (packet9BareProfileFourier J (packet9InitialDensity D g)) j)
    let limit := gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Z J j L)
    (∀ o, (period o).variation univ ≤ price o) →
    (∀ᶠ M : ℕ in atTop, ∀ o, (rows M o).variation univ ≤ price o) →
    (∀ o, Tendsto (fun M => VectorMeasure.etvDist (rows M o) (period o)) atTop (𝓝 0)) →
    (∀ᶠ M : ℕ in atTop, HasSum (fun o => ∫ᵛ x, test o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; rows M o]) (value M)) →
    Tendsto value atTop (𝓝 limit) →
    HasSum (fun o => ∫ᵛ x, test o x ∂[ContinuousLinearMap.mul ℝ ℂ; period o]) limit := by
  intro w rows period test value limit hA hRows hVar hRead hLimit
  have hOccurrenceTest (o : Packet9MarkedOccurrence m) :
      Measurable (test o) ∧ ∀ x, ‖test o x‖ ≤ C :=
    packet9MarkedOccurrenceTest_bounded_measurable D anchor J L C hC hTest o
  let B := ContinuousLinearMap.mul ℝ ℂ
  let v o := ∫ᵛ x, test o x ∂[B; period o]
  have hSummable : Summable v := by
    apply ((ENNReal.summable_toReal hPrice).mul_left (C * ‖B‖)).of_norm_bounded
    intro o
    have hFin : price o ≠ ⊤ := ne_top_of_le_ne_top hPrice (ENNReal.le_tsum o)
    let : IsFiniteMeasure (period o).variation := ⟨(hA o).trans_lt hFin.lt_top⟩
    exact (VectorMeasure.norm_integral_le_of_norm_le_const (μ := period o) (B := B)
      (ae_of_all _ (hOccurrenceTest o).2)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin (hA o))
        (mul_nonneg hC (norm_nonneg _)))
  have hSum := tendsto_signedOccurrenceSum_of_variation rows period (fun _ => test) test hC
    (.of_forall fun _ o => hOccurrenceTest o) (fun _ _ => tendsto_const_nhds) price hPrice hRows hA hVar
  have hTendsto : Tendsto value atTop (𝓝 (∑' o, v o)) :=
    hSum.congr' (hRead.mono fun _ h => h.tsum_eq)
  exact tendsto_nhds_unique hTendsto hLimit ▸ hSummable.hasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
