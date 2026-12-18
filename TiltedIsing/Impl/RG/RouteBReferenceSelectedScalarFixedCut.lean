-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarIncomingCut
public import TiltedIsing.Impl.RG.RouteBReferenceFixedVacuumCut
import TiltedIsing.Impl.RG.MarkedBudgetFullReadout
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Fixed vacuum cuts in the selected scalar Fourier sum -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- Sum histories and then labels on the actual ordered allocation fibre
of the selected scalar test. The two marks retain their original ordinals. -/
theorem routeB_occurrenceFourier_allocation_eq_fixedCut
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (R : SelectedPlaneWords)
    (col : Colour) (q : ReferenceSamplingPlane) {n : ℕ}
    (datum : SourceRGVacuumColorDatum (n+1)) (owner : Fin 2 → Fin (n+1)) :
    let key (d : SelectedP180ScalarShape) :
        Σ a : ℕ, SourceRGVacuumColorDatum (a+1) × (Fin 2 → Fin (a+1)) :=
      ⟨d.r, packet9RouteBVacuumDatum d, fun l => (d.sourceSlots l).1⟩
    let test (x : Pos 0 2) := packet8ForwardPhase q (displacement D x)
    let scale := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    let L := {legs : ∀ i, Fin (datum.degree i + 2) → SelectedPlaneLeg //
      ∀ i k, (legs i k).1.2 = datum.color i k}
    (∑' o : {o : SelectedP180ShapeHistory // key o.1 = ⟨n,datum,owner⟩},
      scale * ∫ᵛ x, test x ∂[Bmul; selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) o.val]) =
      scale * ∑ l : L, ∫ᵛ x, test x ∂[Bmul; selectedPlaneOccurrenceRow
        ((packet9RouteBVacuumShapeFibreEquiv datum owner l).val) D g j R col (.inr 1)] := by
  classical
  intro key test scale L
  have hInt (o : SelectedP180ShapeHistory) :
      (selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) o).Integrable test := by
    let := complexMeasure_isFiniteMeasure_variation
      (selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) o)
    have hTest : Measurable test :=
      (continuous_forwardPhase q).measurable.comp (measurable_displacement D)
    exact Integrable.of_bound hTest.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (norm_forwardPhase q (displacement D x)).le)
  let A := {d : SelectedP180ScalarShape // key d = ⟨n,datum,owner⟩}
  let E : L ≃ A := packet9RouteBVacuumShapeFibreEquiv datum owner
  let H (d : A) := SelectedP180WickOccurrence d.val
  let e : (Σ d : A, H d) ≃ {o : SelectedP180ShapeHistory // key o.1 = ⟨n,datum,owner⟩} :=
    { toFun := fun ⟨d,h⟩ => ⟨⟨d.val,h⟩,d.property⟩
      invFun := fun ⟨⟨d,h⟩,hd⟩ => ⟨⟨d,hd⟩,h⟩
      left_inv := by rintro ⟨⟨d,hd⟩,h⟩; rfl
      right_inv := by rintro ⟨⟨d,h⟩,hd⟩; rfl }
  let : Fintype A := Fintype.ofEquiv L E
  let read (d : SelectedP180ScalarShape) :=
    ∫ᵛ x, test x ∂[Bmul; selectedPlaneOccurrenceRow d D g j R col (.inr 1)]
  change _ = scale * ∑ l : L, read (E l).val
  rw [← e.tsum_eq, tsum_fintype, Fintype.sum_sigma]
  simp only [← Finset.mul_sum]
  congr 1
  refine Eq.trans ?_ (E.sum_comp (fun d : A => read d.val)).symm
  apply Finset.sum_congr rfl
  intro d _
  change (∑ h : H d, ∫ᵛ x, test x ∂[Bmul;
    selectedP180PlaneOccurrenceTerm D g j R col (.inr 1) ⟨d.val,h⟩]) = read d.val
  rw [← VectorMeasure.integral_finsetSum_vectorMeasure (fun h _ => hInt ⟨d.val,h⟩),
    selectedP180PlaneShapeHistorySum_eq_row]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
