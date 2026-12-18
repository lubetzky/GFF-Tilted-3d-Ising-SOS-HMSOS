-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimDilation
public import TiltedIsing.Impl.Reference.PlaneTaylorEngineering
import all TiltedIsing.Impl.Reference.PlaneQuadraticDilation
import Mathlib.Tactic

/-! # Engineering factors for the signed plane Taylor trim -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

private theorem measurable_displacementComponent {X : Type*} [MeasurableSpace X]
    {u : X → ℝ × ℝ} (hu : Measurable u) (i : Fin 2) :
    Measurable (fun x => nativePositionQuadraticComponent (u x) i) := by
  fin_cases i
  · exact hu.fst
  · exact hu.snd

private theorem firstTaylorRow_real_smul {f m : ℕ}
    (pin : Fin f ⊕ Fin m) (i : Fin f × Fin 2)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x => nativePositionQuadraticComponent (x (.inl i.1) - x pin) i.2)
      U.variation) (a : ℝ) :
    nativePositionFirstTaylorRow (referenceUV_reanchor pin) (a • U) i =
      a • nativePositionFirstTaylorRow (referenceUV_reanchor pin) U i := by
  have h : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ =>
      referenceUV_reanchor pin x (.inl i.1)) :=
    (measurable_pi_apply (.inl i.1 : Fin f ⊕ Fin m)).comp (referenceUV_reanchor_measurable pin)
  let moment (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    nativePositionQuadraticComponent (referenceUV_reanchor pin x (.inl i.1)) i.2
  exact referencePlanar_taylorJetMeasure_real_smul 0 U _ (referenceUV_reanchor_measurable pin)
    moment (measurable_displacementComponent h i.2) hInt a

private theorem quadraticTaylorRowP_real_smul
    (k : ℕ) (moment : (ℝ × ℝ) → ℝ) (hm : Measurable moment)
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hInt : Integrable (fun x => moment (x (.inl 1) - x (.inl 0))) U.variation)
    (a : ℝ) :
    nativePositionQuadraticTaylorRowP k moment (a • U) =
      a • nativePositionQuadraticTaylorRowP k moment U := by
  let : IsFiniteMeasure (a • U).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hScaled := hInt.smul_measure_nnreal (c := ‖a‖₊)
  rw [← VectorMeasure.variation_smul] at hScaled
  rw [quadraticTaylorRowP_eq_pinned k moment hm (a • U) hScaled,
    quadraticTaylorRowP_eq_pinned k moment hm U hInt]
  exact referencePlanar_taylorJetMeasure_real_smul k U _ (referenceUV_reanchor_measurable _)
    _ (hm.comp ((measurable_pi_apply _).comp (referenceUV_reanchor_measurable _))) hInt a

/-- Each signed plane Taylor branch preserves the real factor from the
change of engineering units on the incoming coefficient. -/
theorem NativePositionTrim.measure_plane_real_smul
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) U.variation)
    (hQuad : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a b : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) b) U.variation)
    (b : trim.Branch) (a : ℝ) :
    trim.measure nativePositionTrimGeometryP (a • U) b =
      a • trim.measure nativePositionTrimGeometryP U b := by
  cases trim with
  | keep => rfl
  | quadratic hf hm _ =>
    subst f m
    let k : Fin 2 × Fin 2 := b
    exact quadraticTaylorRowP_real_smul 1
      (fun v => nativePositionQuadraticComponent v k.1 * nativePositionQuadraticComponent v k.2)
      ((measurable_displacementComponent measurable_id k.1).mul
        (measurable_displacementComponent measurable_id k.2)) U (hQuad (.inl 0) 1 k.1 k.2) a
  | slope hf hm _ =>
    subst f m
    let k : Fin 2 := b
    exact quadraticTaylorRowP_real_smul 0 (fun v => nativePositionQuadraticComponent v k)
      (measurable_displacementComponent measurable_id k) U (hLin (.inl 0) 1 k) a
  | quartic hf _ _ =>
    let pin : Fin f ⊕ Fin m := .inl (Fin.cast hf.symm 0)
    let k : Fin f × Fin 2 := b
    exact firstTaylorRow_real_smul pin k U (hLin pin k.1 k.2) a
  | marked _ hm _ =>
    let pin : Fin f ⊕ Fin m := .inr (Fin.cast hm.symm 0)
    let k : Fin f × Fin 2 := b
    exact firstTaylorRow_real_smul pin k U (hLin pin k.1 k.2) a

/-- A change of units commutes with every plane Taylor branch when the
output factor includes the powers from the derivatives added by that branch. -/
theorem NativePositionTrim.measure_half_scaled
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) U.variation)
    (hQuad : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a b : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) b) U.variation)
    (b : trim.Branch) (a : ℝ) :
    let half := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => (1/2 : ℝ) • x
    trim.measure nativePositionTrimGeometryP (a • U.map half) b =
      (a * (1/2 : ℝ)^(ordinaryJetOrder (trim.directions b) - ordinaryJetOrder dirs)) •
        (trim.measure nativePositionTrimGeometryP U b).map half := by
  intro half
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let E : X ≃ᵐ X := (Homeomorph.smulOfNeZero (1/2 : ℝ) (by norm_num)).toMeasurableEquiv
  let : IsFiniteMeasure (U.map E).variation := by
    rw [E.measurableEmbedding.variation_map]
    infer_instance
  have hScale (pin : Fin f ⊕ Fin m) (i : Fin f) (c : Fin 2) (x : X) :
      nativePositionQuadraticComponent (E x (.inl i) - E x pin) c =
        (1/2 : ℝ) * nativePositionQuadraticComponent (x (.inl i) - x pin) c := by
    change nativePositionQuadraticComponent
      ((1/2 : ℝ) • x (.inl i) - (1/2 : ℝ) • x pin) c = _
    rw [← smul_sub]
    fin_cases c <;> rfl
  have hLin' (pin : Fin f ⊕ Fin m) (i : Fin f) (c : Fin 2) :
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) c)
        (U.map E).variation := by
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    change Integrable (fun x => nativePositionQuadraticComponent (E x (.inl i) - E x pin) c)
      U.variation
    simpa only [hScale] using (hLin pin i c).const_mul (1/2 : ℝ)
  have hQuad' (pin : Fin f ⊕ Fin m) (i : Fin f) (c d : Fin 2) :
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) c *
        nativePositionQuadraticComponent (x (.inl i) - x pin) d) (U.map E).variation := by
    rw [E.measurableEmbedding.variation_map, integrable_map_equiv]
    change Integrable (fun x => nativePositionQuadraticComponent (E x (.inl i) - E x pin) c *
      nativePositionQuadraticComponent (E x (.inl i) - E x pin) d) U.variation
    simp only [hScale]
    convert (hQuad pin i c d).const_mul ((1/2 : ℝ)^2) using 1
    funext x
    ring
  have h := trim.measure_plane_real_smul (U.map E) hLin' hQuad' b a
  change trim.measure nativePositionTrimGeometryP (a • U.map half) b =
    a • trim.measure nativePositionTrimGeometryP (U.map half) b at h
  rw [h, trim.measure_half U hLin hQuad b, smul_smul]

/-- The pretrim and outgoing engineering factors account for all
derivatives of the signed Taylor branch. -/
theorem NativePositionTrim.measure_half_engineering
    {f m : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hLin : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a) U.variation)
    (hQuad : ∀ (pin : Fin f ⊕ Fin m) (i : Fin f) (a b : Fin 2),
      Integrable (fun x => nativePositionQuadraticComponent (x (.inl i) - x pin) a *
        nativePositionQuadraticComponent (x (.inl i) - x pin) b) U.variation)
    (b : trim.Branch) :
    let half := fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => (1/2 : ℝ) • x
    let weight (k : ℕ) := (Real.sqrt (1/2))^f * (1/2 : ℝ)^(k+m) / (1/2 : ℝ)^2
    trim.measure nativePositionTrimGeometryP (weight (ordinaryJetOrder dirs) • U.map half) b =
      weight (ordinaryJetOrder (trim.directions b)) •
        (trim.measure nativePositionTrimGeometryP U b).map half := by
  intro half weight
  rw [trim.measure_half_scaled U hLin hQuad b]
  have hOrder : ordinaryJetOrder dirs ≤ ordinaryJetOrder (trim.directions b) := by
    cases trim with
    | keep => exact le_rfl
    | quadratic _ _ h => simp [h]
    | slope hf hm h =>
      have hout := (NativePositionTrim.slope hf hm h).irrelevant b
      omega
    | quartic _ _ h => simp [h]
    | marked _ _ h => simp [h]
  have hExp : ordinaryJetOrder dirs + m +
      (ordinaryJetOrder (trim.directions b) - ordinaryJetOrder dirs) =
        ordinaryJetOrder (trim.directions b) + m := by omega
  congr 1
  dsimp only [weight]
  rw [← hExp, pow_add]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
