-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.PlaneRowCoordinates
public import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

/-! # Marked rows read as ordinary rows of the fermion coordinates

A row of the marked sector (`Fin f ⊕ Fin m` positions) is read by a test that ignores the source
coordinates. Restoring the common Haar translation commutes with the forgetful map to the fermion
coordinates (the lift sign `referenceUV_liftSign` only involves the fermion slots), hence the
marked successor word is the ordinary word of the pushforward measure. This lets `firstShellRow_retained_grid` be reused for the
marked rows. Template for the commutation: `referenceUV_restoreCoefficient_map_permutations`. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

/-- The forgetful map from `f` fermion and `m` source positions to the fermion positions. -/
def fermionRestrict (f m : ℕ) (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
    (Fin f ⊕ Fin 0) → ℝ × ℝ :=
  Sum.elim (fun k => x (.inl k)) Fin.elim0

theorem measurable_fermionRestrict (f m : ℕ) : Measurable (fermionRestrict f m) :=
  Measurable.of_eval fun i => by
    rcases i with k | k
    · exact measurable_pi_apply (Sum.inl k)
    · exact k.elim0

private theorem haar_variation (L : ℝ) [Fact (0 < L)] :
    (referenceUV_haarCoefficient L).variation = volume := by
  rw [referenceUV_haarCoefficient, Measure.variation_withDensityᵥ (integrable_const _)]
  simp

private theorem sign_measurable {f q : ℕ} (L : ℝ) [Fact (0 < L)] :
    Measurable (fun p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin q) → ℝ × ℝ) =>
      referenceUV_liftSign (referenceUV_restoreLiftImages L p)) := by
  have hs : Measurable (referenceUV_liftSign (f := f) (q := q)) := measurable_of_countable _
  exact hs.comp (referenceUV_restoreLiftImages_measurable L)

private theorem product_map_right
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (p : Y → Z) (hp : Measurable p) :
    μ.prod (ν.map p) (ContinuousLinearMap.mul ℝ ℂ) =
      (μ.prod ν (ContinuousLinearMap.mul ℝ ℂ)).map (Prod.map id p) := by
  apply VectorMeasure.prod_eq_of_forall_apply_prod
  intro A C hA hC
  rw [VectorMeasure.map_apply _ (measurable_id.prodMap hp) (hA.prod hC)]
  change (μ.prod ν _ (A ×ˢ (p ⁻¹' C))) = _
  rw [VectorMeasure.prod_apply, VectorMeasure.map_apply _ hp hC]

/-- Haar restoration commutes with forgetting the source slots (the signed lift of the fermion
slots is unchanged, and the source slots are restored by the same common translation). -/
theorem referenceUV_restoreCoefficient_map_fermionRestrict {f m : ℕ}
    (L : ℝ) [Fact (0 < L)] (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] :
    referenceUV_restoreCoefficient L (μ.map (fermionRestrict f m)) =
      (referenceUV_restoreCoefficient L μ).map (fermionRestrict f m) := by
  let Y := (Fin f ⊕ Fin m) → ℝ × ℝ
  let T := ReferenceUVSquareTorus L
  let F := fermionRestrict f m
  let G := Prod.map (id : T → T) F
  let B := ContinuousLinearMap.mul ℝ ℂ
  let τ := (referenceUV_haarCoefficient L).prod μ B
  let S := fun (x : T × Y) => referenceUV_liftSign (referenceUV_restoreLiftImages L x)
  let S' := fun (x : T × ((Fin f ⊕ Fin 0) → ℝ × ℝ)) =>
    referenceUV_liftSign (referenceUV_restoreLiftImages L x)
  let R := referenceUV_restoreLift (I := Fin f ⊕ Fin m) L
  let R' := referenceUV_restoreLift (I := Fin f ⊕ Fin 0) L
  have hF : Measurable F := measurable_fermionRestrict f m
  have hG : Measurable G := measurable_id.prodMap hF
  have hR : Measurable R := referenceUV_restoreLift_measurable L
  have hS' : Measurable S' := sign_measurable L
  have h1 (x : T × ((Fin f ⊕ Fin 0) → ℝ × ℝ)) : ‖S' x‖ ≤ 1 := by
    apply le_of_eq
    simpa using congrArg ENNReal.toReal
      (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L x))
  have hs : S' ∘ G = S := rfl
  have hRG : R' ∘ G = F ∘ R := by
    funext x i
    rcases i with k | k
    · rfl
    · exact k.elim0
  have : IsFiniteMeasure (referenceUV_haarCoefficient L).variation := by
    rw [haar_variation]
    infer_instance
  have : IsFiniteMeasure τ.variation := by unfold τ; infer_instance
  change (((referenceUV_haarCoefficient L).prod (μ.map F) B).withDensity S' B).map R' =
    ((τ.withDensity S B).map R).map F
  rw [product_map_right _ _ F hF, referenceUV_map_withDensity_pullback τ G hG S' hS' 1 h1, hs]
  ext A hA
  have hR' : Measurable R' := referenceUV_restoreLift_measurable L
  rw [VectorMeasure.map_apply _ hR' hA, VectorMeasure.map_apply _ hG (hR' hA),
    VectorMeasure.map_apply _ hF hA, VectorMeasure.map_apply _ hR (hF hA)]
  have : G ⁻¹' (R' ⁻¹' A) = R ⁻¹' (F ⁻¹' A) := by
    rw [← Set.preimage_comp, ← Set.preimage_comp, hRG]
  rw [this]

/-- **Retained-mode adapter**: the successor word of a row
with `m` source slots is the ordinary word of the pushforward of the row to its fermion
coordinates. No parity of `f` is needed. -/
theorem nativeSuccessorPairedJetWord_eq_ordinary_map {f m : ℕ} (c L T : ℝ) [Fact (0 < T)]
    (a : ℂ) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    nativeSuccessorPairedJetWord c L T a β dirs μ =
      nativeOrdinaryPairedJetWord c L T a β dirs (μ.map (fermionRestrict f m)) := by
  classical
  refine (basis (irDim c L)).ext_elem fun u => ?_
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, coord_nativeSuccessorPairedJetWord,
    nativeOrdinaryPairedJetWord_coord, referenceUV_restoreCoefficient_map_fermionRestrict]
  unfold nativeSuccessorPairedJetCoord
  let d (l : Fin f) : List (ℝ × ℝ) := (dirs l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  obtain ⟨hm, K, hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis (irDim c L)).coord u) β d
  let G' (y : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
    nativeOrdinaryLabelledRetainedRead c L T a ((basis (irDim c L)).coord u) β d (y ∘ Sum.inl)
  have hG' : Measurable G' :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l))
  have : IsFiniteMeasure (referenceUV_restoreCoefficient T μ).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T μ)
  have hi : (referenceUV_restoreCoefficient T μ).Integrable (G' ∘ fermionRestrict f m) :=
    Integrable.of_bound (hG'.comp (measurable_fermionRestrict f m)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun x => hK _)
  change _ = ∫ᵛ y, G' y ∂[ContinuousLinearMap.mul ℝ ℂ;
    (referenceUV_restoreCoefficient T μ).map (fermionRestrict f m)]
  rw [VectorMeasure.integral_map (measurable_fermionRestrict f m) hG'.aestronglyMeasurable hi]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
