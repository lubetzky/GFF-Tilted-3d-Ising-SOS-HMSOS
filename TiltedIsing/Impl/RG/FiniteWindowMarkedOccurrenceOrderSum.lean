-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceRows

/-! # Summing the signed scalar occurrences by connected order -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed reads at fixed connected order combine on the original occurrence carrier.
A summable variation price justifies this regrouping for bounded measurable tests, including
the individual conserved Fourier blocks of the profile read. -/
theorem packet9MarkedPeriodOccurrence_hasSum_of_connectedOrders
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m) (j : ℕ)
    (z : ℝ → ℂ) (L : ℝ) (U : (Fin m → Bool) → SelectedPlaneWords)
    (F : Packet9MarkedOccurrence m → Pos 0 m → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hTest : ∀ o, Measurable (F o) ∧ ∀ x, ‖F o x‖ ≤ C)
    (price : Packet9MarkedOccurrence m → ℝ≥0∞) (hPrice : (∑' o, price o) ≠ ⊤)
    (a : ℕ → ℂ) (v : ℂ) (hSum : HasSum a v) :
    let row (o : Packet9MarkedOccurrence m) := packet9MarkedPeriodOccurrence D anchor j z L (U o.1) o
    let read (o : Packet9MarkedOccurrence m) :=
      ∫ᵛ x, F o x ∂[ContinuousLinearMap.mul ℝ ℂ; row o]
    (∀ o, (row o).variation univ ≤ price o) →
    (∀ r : ℕ, HasSum (fun o : {o : Packet9MarkedOccurrence m // o.2.2.1.r = r} => read o)
      (a r)) →
    HasSum read v := by
  intro row read hRows hOrder
  let order (o : Packet9MarkedOccurrence m) := o.2.2.1.r
  let e := Equiv.sigmaFiberEquiv order
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hAbs : Summable read := by
    apply ((ENNReal.summable_toReal hPrice).mul_left (C * ‖B‖)).of_norm_bounded
    intro o
    have hFin : price o ≠ ⊤ := ne_top_of_le_ne_top hPrice (ENNReal.le_tsum o)
    let : IsFiniteMeasure (row o).variation := ⟨(hRows o).trans_lt hFin.lt_top⟩
    exact (VectorMeasure.norm_integral_le_of_norm_le_const (μ := row o) (B := B)
      (ae_of_all _ (hTest o).2)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin (hRows o))
        (mul_nonneg hC (norm_nonneg _)))
  exact e.hasSum_iff.mp (hSum.sigma_of_hasSum hOrder (e.summable_iff.mpr hAbs))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
