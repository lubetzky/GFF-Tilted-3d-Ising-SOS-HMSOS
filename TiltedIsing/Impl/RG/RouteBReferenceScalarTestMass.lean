-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedScalarFourier
import TiltedIsing.Impl.RG.ReferencePlanarCoefficientTransfer

/-! # Absolute mass of the tested localized scalar shapes -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The localized receiving reserve bounds the signed Fourier-tested
shape rows by a summable sequence independent of the external momentum.
The bound groups the variations of the compatible histories in each shape. -/
theorem routeB_pairRead_shapes_testEnvelope_of_localizedRows
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (j : ℕ) (col : Colour) (hκ : 0 ≤ κ) :
    let R l := receiverWords D g c l (V l)
    absoluteRowsTaylorLocalized D g κ R →
    ∃ M : SelectedP180ScalarShape → ℝ≥0∞, (∑' d, M d) < ⊤ ∧
      ∀ (q : ReferenceSamplingPlane) d,
      ‖((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        (∫ᵛ x, packet8ForwardPhase q (displacement D x)
          ∂[ContinuousLinearMap.mul ℝ ℂ; selectedPlaneOccurrenceRow d D g j (R j) col (.inr 1)])‖ₑ
        ≤ M d := by
  classical
  intro R hRows
  let rows (o : SelectedP180ShapeHistory) :=
    selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
  let A := ‖((packet7InitialRadius D / 2 : ℝ) : ℂ)^2‖ₑ
  let M (d : SelectedP180ScalarShape) := A * ∑ H : SelectedP180WickOccurrence d,
    (rows ⟨d, H⟩).variation univ
  have hMass : (∑' o, (rows o).variation univ) ≠ ⊤ :=
    routeB_localizedScalarVariation_of_absoluteRows D g κ R hκ hRows j col
  refine ⟨M, ?_, ?_⟩
  · change (∑' d, A * ∑ H : SelectedP180WickOccurrence d, (rows ⟨d,H⟩).variation univ) < ⊤
    have hGroup : (∑' d, ∑ H : SelectedP180WickOccurrence d, (rows ⟨d,H⟩).variation univ) =
        ∑' o : SelectedP180ShapeHistory, (rows o).variation univ := by
      rw [ENNReal.tsum_sigma' (fun o : SelectedP180ShapeHistory => (rows o).variation univ)]
      exact tsum_congr fun d => (tsum_fintype (fun H : SelectedP180WickOccurrence d =>
        (rows ⟨d,H⟩).variation univ)).symm
    rw [ENNReal.tsum_mul_left, hGroup]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top enorm_ne_top hMass)
  · intro q d
    rw [enorm_mul]
    apply mul_le_mul' le_rfl
    have hTest (x : Pos 0 2) : ‖packet8ForwardPhase q (displacement D x)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, norm_forwardPhase, ENNReal.ofReal_one]
    have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
      (μ := selectedPlaneOccurrenceRow d D g j (R j) col (.inr 1))
      (B := ContinuousLinearMap.mul ℝ ℂ) (Eventually.of_forall hTest)
    simp only [ContinuousLinearMap.opENorm_mul, one_mul] at hInt
    refine hInt.trans ?_
    rw [← selectedP180PlaneShapeHistorySum_eq_row D g j d (R j) col (.inr 1)]
    exact referencePlanar_variation_finsetSum_univ_le Finset.univ
      (fun H : SelectedP180WickOccurrence d => rows ⟨d,H⟩)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
