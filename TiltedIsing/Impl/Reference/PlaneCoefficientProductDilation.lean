-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # Transport of signed incoming coefficient products -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem vectorMeasure_map_comp {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (U : VectorMeasure X ℂ) (f : X → Y) (g : Y → Z)
    (hf : Measurable f) (hg : Measurable g) :
    (U.map f).map g = U.map (g ∘ f) := by
  ext s hs
  rw [VectorMeasure.map_apply _ hg hs, VectorMeasure.map_apply _ hf (hg hs),
    VectorMeasure.map_apply _ (hg.comp hf) hs]
  rfl

private theorem complexMeasure_prod_scaled_maps {X Y X' Y' : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace X'] [MeasurableSpace Y']
    (U : VectorMeasure X ℂ) (V : VectorMeasure Y ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (f : X → X') (g : Y → Y') (hf : Measurable f) (hg : Measurable g)
    (a b : ℂ) :
    (a • U.map f).prod (b • V.map g) (ContinuousLinearMap.mul ℝ ℂ) =
      (a*b) • (U.prod V (ContinuousLinearMap.mul ℝ ℂ)).map (fun x => (f x.1, g x.2)) := by
  let : IsFiniteMeasure (U.map f).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let : IsFiniteMeasure (V.map g).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let : IsFiniteMeasure (a • U.map f).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  let : IsFiniteMeasure (b • V.map g).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro s t hs ht
  have h : Measurable (fun x : X × Y => (f x.1, g x.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  simp only [ContinuousLinearMap.mul_apply',
    VectorMeasure.smul_apply, smul_eq_mul]
  rw [VectorMeasure.map_apply _ hf hs, VectorMeasure.map_apply _ hg ht,
    VectorMeasure.map_apply _ h (hs.prod ht)]
  change (a*b) * (U.prod V (ContinuousLinearMap.mul ℝ ℂ)) ((f ⁻¹' s) ×ˢ (g ⁻¹' t)) = _
  rw [VectorMeasure.prod_apply, ContinuousLinearMap.mul_apply']
  ring

/-- Dilating every incoming block commutes with the signed coefficient
product. The product of the engineering factors is outside the position map. -/
theorem referenceUV_coefficientProduct_scaled_maps {n : ℕ}
    {X Y : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (U : ∀ i, VectorMeasure (X i) ℂ) [hU : ∀ i, IsFiniteMeasure (U i).variation]
    (F : ∀ i, X i → Y i) (hF : ∀ i, Measurable (F i)) (a : Fin n → ℂ) :
    referenceUV_coefficientProduct (fun i => a i • (U i).map (F i)) =
      (∏ i, a i) • (referenceUV_coefficientProduct U).map (fun x i => F i (x i)) := by
  induction n with
  | zero =>
    rw [referenceUV_coefficientProduct, referenceUV_coefficientProduct, Fin.prod_univ_zero,
      one_smul, map_dirac' _ (Measurable.of_eval fun i => i.elim0)]
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    let idx := (0 : Fin (n+1)).succAbove
    let V := referenceUV_coefficientProduct (fun i : Fin n => U (idx i))
    let G (x : ∀ i : Fin n, X (idx i)) (i : Fin n) := F (idx i) (x i)
    let eX := (MeasurableEquiv.piFinSuccAbove X 0).symm
    let eY := (MeasurableEquiv.piFinSuccAbove Y 0).symm
    let f := fun x : ∀ i, X i => fun i => F i (x i)
    let P := (U 0).prod V (ContinuousLinearMap.mul ℝ ℂ)
    let b := ∏ i : Fin n, a (idx i)
    let : IsFiniteMeasure (U 0).variation := hU 0
    let : ∀ i : Fin n, IsFiniteMeasure (U (idx i)).variation := fun i => hU (idx i)
    let : IsFiniteMeasure V.variation := referenceUV_coefficientProduct_finite _
    have hG : Measurable G := Measurable.of_eval fun i => (hF (idx i)).comp (measurable_pi_apply i)
    have hf : Measurable f := Measurable.of_eval fun i => (hF i).comp (measurable_pi_apply i)
    have hTail : referenceUV_coefficientProduct (fun i : Fin n => a (idx i) • (U (idx i)).map (F (idx i))) =
        b • V.map G := ih _ _ (fun i => hF (idx i)) _
    change (((a 0 • (U 0).map (F 0)).prod _ (ContinuousLinearMap.mul ℝ ℂ)).map eY) =
      (∏ i, a i) • (P.map eX).map f
    rw [hTail, complexMeasure_prod_scaled_maps _ _ _ _ (hF 0) hG, VectorMeasure.map_smul,
      Fin.prod_univ_succAbove _ 0]
    let pMap (x : X 0 × (∀ i : Fin n, X (idx i))) := (F 0 x.1, G x.2)
    have hPM : Measurable pMap := ((hF 0).comp measurable_fst).prodMk (hG.comp measurable_snd)
    change (a 0 * b) • (P.map pMap).map eY = (a 0 * b) • (P.map eX).map f
    rw [vectorMeasure_map_comp _ _ _ hPM eY.measurable,
      vectorMeasure_map_comp _ _ _ eX.measurable hf]
    have hComp : eY ∘ pMap = f ∘ eX := by
      funext x
      apply eY.symm.injective
      simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
      have hX := eX.symm_apply_apply x
      refine Prod.ext ?_ ?_
      · exact (congrArg (F 0 ∘ Prod.fst) hX).symm
      · funext i
        exact (congrArg (F (idx i)) (congrFun (congrArg Prod.snd hX) i)).symm
    rw [hComp]

end TiltedIsing.Impl.Reference.Packet7R1
