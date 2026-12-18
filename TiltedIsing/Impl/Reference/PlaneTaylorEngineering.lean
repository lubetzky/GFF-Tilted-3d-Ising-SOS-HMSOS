-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTaylorDilation
public import TiltedIsing.Impl.Reference.SquareChartQuadraticTrim
import all TiltedIsing.Impl.Reference.PositionTrimLiftAgreement
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Tactic

/-! # Signed scalar transport through the Taylor segment -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The Taylor segment preserves a real scalar multiplying the signed
incoming coefficient. The moment is integrable in the incoming variation. -/
theorem referencePlanar_taylorJetMeasure_real_smul
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (hmInt : Integrable m μ.variation) (a : ℝ) :
    referencePlanar_p115_taylorJetMeasure k (a • μ) u m =
      a • referencePlanar_p115_taylorJetMeasure k μ u m := by
  let : IsFiniteMeasure (a • μ).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hmScaled : Integrable m (a • μ).variation := by
    rw [VectorMeasure.variation_smul]
    exact hmInt.smul_measure_nnreal
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k (a • μ) u m).variation :=
    finiteVariation_taylorJetMeasure k (a • μ) u hu m hmScaled hm
  let : IsFiniteMeasure (referencePlanar_p115_taylorJetMeasure k μ u m).variation :=
    finiteVariation_taylorJetMeasure k μ u hu m hmInt hm
  ext S hS
  let G := S.indicator (fun _ : E => (1 : ℂ))
  have hG : Measurable G := measurable_const.indicator hS
  have hB (y : E) : ‖G y‖ ≤ 1 := by
    by_cases hy : y ∈ S <;> simp [G, hy]
  let B := ContinuousLinearMap.mul ℝ ℂ
  have h : (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k (a • μ) u m]) =
      a • (∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure k μ u m]) := by
    rw [referencePlanar_p115_taylorJetMeasure_pair k (a • μ) u hu m hm hmScaled G hG 1 hB,
      referencePlanar_p115_taylorJetMeasure_pair k μ u hu m hm hmInt G hG 1 hB,
      VectorMeasure.integral_smul_vectorMeasure]
  simpa only [G, B, VectorMeasure.integral_indicator_const _ hS,
    ContinuousLinearMap.mul_apply', one_mul, _root_.smul_apply] using h

/-- Under a common change of position units, the first derivative's
moment factor converts the pretrim engineering factor into the output
factor. This is the branch used by the quartic and centered source atom. -/
theorem nativePositionFirstTaylorRow_plane_half_engineering
    {f m : ℕ} (pin : Fin f ⊕ Fin m) (i : Fin f × Fin 2)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x => nativePositionQuadraticComponent (x (.inl i.1) - x pin) i.2)
      U.variation) (a : ℝ) :
    let X := (Fin f ⊕ Fin m) → ℝ × ℝ
    let half (x : X) := (1/2 : ℝ) • x
    let row := fun V => nativePositionFirstTaylorRow (referenceUV_reanchor pin) V i
    (a * (1/2 : ℝ)) • (row U).map half = row (a • U.map half) := by
  intro X half row
  let E : X ≃ᵐ X := (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
  let u : X → X := referenceUV_reanchor pin
  let moment (x : X) := nativePositionQuadraticComponent (u x (.inl i.1)) i.2
  change Integrable moment U.variation at hInt
  have hu : Measurable u := referenceUV_reanchor_measurable _
  have hm : Measurable moment := by
    have hf := (measurable_pi_apply (.inl i.1 : Fin f ⊕ Fin m)).comp hu
    rcases i with ⟨i, k⟩
    fin_cases k
    · exact hf.fst
    · exact hf.snd
  let : IsFiniteMeasure (U.map E).variation := by
    rw [E.measurableEmbedding.variation_map]
    infer_instance
  have hmInt : Integrable moment (U.map E).variation := by
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    change Integrable (fun x => moment (E x)) U.variation
    have hScale (x : X) : moment (E x) = (1/2 : ℝ) * moment x := by
      dsimp only [moment, u, referenceUV_reanchor]
      change nativePositionQuadraticComponent
        ((1/2 : ℝ) • x (.inl i.1) - (1/2 : ℝ) • x pin) i.2 = _
      rw [← smul_sub]
      rcases i with ⟨i, k⟩
      fin_cases k <;> rfl
    simpa only [hScale] using hInt.const_mul (1/2 : ℝ)
  have hScaled : row (a • U.map half) = a • row (U.map half) :=
    referencePlanar_taylorJetMeasure_real_smul 0 (U.map E) u hu moment hm hmInt a
  have hHalf : row (U.map half) = (1/2 : ℝ) • (row U).map half :=
    nativePositionFirstTaylorRow_plane_half pin i U hInt
  rw [hScaled, hHalf, smul_smul]

end TiltedIsing.Impl.Reference.Packet7R1
