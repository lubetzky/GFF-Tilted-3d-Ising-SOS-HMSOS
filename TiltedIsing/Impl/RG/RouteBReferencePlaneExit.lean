-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
public import TiltedIsing.Impl.Reference.ContinuumReceivingMeasureSum

/-! # Testing the signed plane occurrence sum on the receiver's scalar row -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference.Packet7R1

private theorem routeB_hasSum_integral_of_setwise
    {I X : Type*} [Countable I] [MeasurableSpace X]
    (rows : I → VectorMeasure X ℂ) (μ : VectorMeasure X ℂ)
    (hMass : (∑' o, (rows o).variation univ) ≠ ⊤)
    (hSum : ∀ E, MeasurableSet E → HasSum (fun o => rows o E) (μ E))
    (T : X → ℂ) (hT : Measurable T) {C : ℝ} (hC : ∀ x, ‖T x‖ ≤ C) :
    HasSum (fun o => ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; rows o])
      (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) := by
  classical
  letI : Encodable I := Encodable.ofCountable I
  let e : I → ℕ := Encodable.encode
  have he : Function.Injective e := Encodable.encode_injective
  let ν := Function.extend e rows 0
  have hν (i : I) : ν (e i) = rows i := he.extend_apply _ _ _
  have hzero (n : ℕ) (hn : n ∉ Set.range e) : ν n = 0 :=
    Function.extend_apply' _ _ _ hn
  have hMass' : (∑' n, (ν n).variation univ) ≠ ⊤ := by
    have h : (∑' n, (ν n).variation univ) = ∑' i, (rows i).variation univ := by
      have hSupport : Function.support (fun n => (ν n).variation univ) ⊆ Set.range e :=
        Function.support_subset_iff'.2 (fun n hn => by simp [hzero n hn])
      simpa only [hν] using (he.tsum_eq hSupport).symm
    rw [h]
    exact hMass
  have hμ : referenceUV_sumCoefficients ν hMass' = μ := by
    ext E hE : 1
    change (∑' n, ν n E) = μ E
    exact ((he.hasSum_iff (fun n hn => by simp [hzero n hn])).mp
      ((hSum E hE).congr_fun fun i => by rw [Function.comp_apply, hν i])).tsum_eq
  have hs := hasSum_receivingMeasureSum_integral ν hMass' T hT hC
  rw [hμ] at hs
  exact ((he.hasSum_iff (fun n hn => by simp [hzero n hn])).mpr hs).congr_fun
    (fun i => by rw [Function.comp_apply, hν i])

/-- For the prepared words appearing in the plane receiver's scalar
clause, the signed occurrence tests sum to the tested receiver row.
The test may depend on the ordered source colours. -/
theorem routeB_planeOccurrenceIntegralSum_of_setwiseStep
    (D : AdaptedInfraredCutoffData) (g : ℝ) (V : State) (j : ℕ)
    (hStep : ∀ E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => scalarRow D g V j o col E)
        (V j 0 2 Fin.elim0 col E))
    (hMass : (∑' o : SelectedP180ScalarOccurrence,
      (scalarRow D g V j o.2 o.1).variation univ) ≠ ⊤)
    (T : Colour → Pos 0 2 → ℂ) (hT : ∀ col, Measurable (T col))
    (C : Colour → ℝ) (hC : ∀ col x, ‖T col x‖ ≤ C col) :
    HasSum (fun o : SelectedP180ScalarOccurrence =>
      ∫ᵛ x, T o.1 x ∂[ContinuousLinearMap.mul ℝ ℂ; scalarRow D g V j o.2 o.1])
      (∑ col : Colour, ∫ᵛ x, T col x ∂[ContinuousLinearMap.mul ℝ ℂ; V j 0 2 Fin.elim0 col]) := by
  letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  have hColour (col : Colour) : (∑' o : SelectedP180ShapeHistory,
      (scalarRow D g V j o col).variation univ) ≠ ⊤ := by
    let f : SelectedP180ShapeHistory → SelectedP180ScalarOccurrence := fun o => ⟨col, o⟩
    have hf : Function.Injective f := @sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col
    let mass (o : SelectedP180ScalarOccurrence) := (scalarRow D g V j o.2 o.1).variation univ
    change (∑' o, mass (f o)) ≠ ⊤
    exact ne_top_of_le_ne_top hMass (ENNReal.tsum_comp_le_tsum_of_injective hf mass)
  exact selectedP180OccurrenceColourReadoutSum
    (fun o col _ => ∫ᵛ x, T col x ∂[ContinuousLinearMap.mul ℝ ℂ; scalarRow D g V j o col])
    (fun col _ => ∫ᵛ x, T col x ∂[ContinuousLinearMap.mul ℝ ℂ; V j 0 2 Fin.elim0 col])
    0 (fun col => routeB_hasSum_integral_of_setwise _ _ (hColour col)
      (fun E hE => hStep E hE col) _ (hT col) (hC col))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
