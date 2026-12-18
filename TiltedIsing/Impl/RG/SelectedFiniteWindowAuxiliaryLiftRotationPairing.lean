-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFieldSymmetry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftRotationCancellation
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import TiltedIsing.Impl.Reference.W4B1OrdinarySector

/-! # Rotation of the tested auxiliary seed at a fixed centre -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem liftPlaneFiniteVariation (w : Window) (hL : 1 ≤ w.L) (r : ℕ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (o : Slots f 0) :
    IsFiniteMeasure (lift w r Fin.elim0 β o).plane.variation := by
  have hFinite := finiteWindowLift_planarSteinerMass_lt_top w r hL hf 0 0 Fin.elim0 β o
  let : Nonempty (Slots f 0) := ⟨o⟩
  have hWeight (x : Pos f 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
    simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
  simp only [hWeight, lintegral_one] at hFinite
  exact ⟨hFinite⟩

private theorem boundedPairing_continuous {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (F : Y × X → ℂ)
    (hF : Continuous F) (hBound : ∀ y x, ‖F (y,x)‖ ≤ 1) :
    Continuous fun y => ∫ᵛ x, F (y,x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  apply VectorMeasure.continuous_of_dominated (bound := fun _ => 1)
  · intro y
    exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro y
    exact Filter.Eventually.of_forall (hBound y)
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun x =>
      hF.comp (continuous_id.prodMk continuous_const)

private theorem auxiliaryCentre_integral_quarterTurn (B : ℝ) (G : ℝ × ℝ → ℂ)
    (hG : Continuous G) (K : ℝ) (hNorm : ∀ y, ‖G y‖ ≤ K) :
    let I := Set.Ioc (-(B/2)) (B/2)
    (∫ y in I, ∫ z in I, G (-z,y)) = ∫ y in I, ∫ z in I, G (y,z) := by
  intro I
  let rot : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))
  let m := (volume : Measure ℝ).restrict I
  let : IsFiniteMeasure m :=
    isFiniteMeasure_restrict.mpr ((measure_Ioc_lt_top : (volume : Measure ℝ) I < ⊤).ne)
  have hRot : MeasurePreserving rot (m.prod m) (m.prod m) :=
    (finiteWindow_auxiliaryHaar_measurePreserving B).1
  have hInt : Integrable G (m.prod m) :=
    Integrable.of_bound hG.aestronglyMeasurable K (Filter.Eventually.of_forall hNorm)
  have hIntRot : Integrable (fun y => G (rot y)) (m.prod m) :=
    hRot.integrable_comp_of_integrable hInt
  change (∫ y, ∫ z, G (rot (y,z)) ∂m ∂m) = ∫ y, ∫ z, G (y,z) ∂m ∂m
  rw [integral_integral (f := fun y z => G (rot (y,z))) hIntRot,
    integral_integral (f := fun y z => G (y,z)) hInt]
  exact hRot.integral_comp' G

/-- At one coupling order, rotation of the tested field word inside the
auxiliary seed transports the centre and leaves the signed lift unchanged
in the resulting pairing. -/
theorem finiteWindowLift_ordinary_quarterTurn_fieldPair
    (w : Window) (hL : 1 ≤ w.L) (B : ℝ) (hB : 0 < B) (r : ℕ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (o : Slots f 0) (y : ℝ × ℝ)
    (read : Alg (irDim (packet7InitialRadius w.D) B) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let A := nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB
    let word (y : ℝ × ℝ) (x : Pos f 0) :=
      (List.ofFn fun i => field c B (β i) (x (.inl i) + y)).prod
    let μ := (lift w (r+1) Fin.elim0 β o).plane
    Measurable (fun x => read (word (-y.2,y.1) x)) →
    (∀ x, ‖read (word (-y.2,y.1) x)‖ ≤ 1) →
    (∫ᵛ x, read (A (word y x)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ᵛ x, read (word (-y.2,y.1) x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro c A word μ hRead hBound
  let rot : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    MeasurableEquiv.prodComm.trans ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))
  let e : Pos f 0 ≃ᵐ Pos f 0 := MeasurableEquiv.piCongrRight (fun _ => rot)
  let d : ℂ := ∏ i, if (β i).2 then 1 else if (β i).1 then Complex.I else -Complex.I
  let F (x : Pos f 0) := read (word (-y.2,y.1) x)
  have hMap : d • μ.map e = μ :=
    finiteWindowLift_ordinary_plane_quarterTurn_cancelFieldPhase w hL r β o
  have hField (x : Pos f 0) : read (A (word y x)) = d * F (e x) := by
    have hw := finiteWindow_fieldWord_quarterTurn (packet7InitialRadius_pos w.D) hB β
      (fun i => x (.inl i) + y)
    change A (word y x) = d • _ at hw
    rw [hw, map_smul, smul_eq_mul]
    congr 2
    unfold word
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext i
    apply congrArg (field c B (β i))
    change (-(x (.inl i) + y).2, (x (.inl i) + y).1) =
      (- (x (.inl i)).2 + -y.2, (x (.inl i)).1 + y.1)
    exact Prod.ext (neg_add _ _) rfl
  let : IsFiniteMeasure μ.variation := liftPlaneFiniteVariation w hL (r+1) hf β o
  letI : IsFiniteMeasure (μ.map e).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hInt : μ.Integrable (fun x => F (e x)) :=
    Integrable.of_bound (C := 1) (hRead.comp e.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hBound (e x))
  simp_rw [hField]
  rw [referenceUV_pair_const_mul μ _ hInt d, ← VectorMeasure.integral_map_equiv e F,
    ← integral_complex_smul_vectorMeasure (μ.map e) d F hRead hBound, hMap]

/-- At a fixed order, the two Haar integrations in the auxiliary seed
remove the rotation of the centre from the tested word pairing. -/
theorem finiteWindowLift_ordinary_quarterTurn_haarFieldPair
    (w : Window) (hL : 1 ≤ w.L) (B : ℝ) (hB : 0 < B) (r : ℕ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (o : Slots f 0)
    (read : Alg (irDim (packet7InitialRadius w.D) B) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let A := nativeQuarterTurnAction (packet7InitialRadius_pos w.D) hB
    let word (y : ℝ × ℝ) (x : Pos f 0) :=
      (List.ofFn fun i => field c B (β i) (x (.inl i) + y)).prod
    let μ := (lift w (r+1) Fin.elim0 β o).plane
    let I := Set.Ioc (-(B/2)) (B/2)
    Continuous (fun p : (ℝ × ℝ) × Pos f 0 => read (word p.1 p.2)) →
    (∀ y x, ‖read (word y x)‖ ≤ 1) →
    (∫ y in I, ∫ z in I, ∫ᵛ x, read (A (word (y,z) x))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ y in I, ∫ z in I, ∫ᵛ x, read (word (y,z) x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro c A word μ I hCont hBound
  let G (y : ℝ × ℝ) :=
    ∫ᵛ x, read (word y x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  let : IsFiniteMeasure μ.variation := liftPlaneFiniteVariation w hL (r+1) hf β o
  let F (p : (ℝ × ℝ) × Pos f 0) := read (word p.1 p.2)
  have hF : Continuous F := hCont
  have hG : Continuous G := boundedPairing_continuous μ F hF hBound
  have hNorm (y : ℝ × ℝ) : ‖G y‖ ≤
      1 * ‖ContinuousLinearMap.mul ℝ ℂ‖ * μ.variation.real Set.univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hBound y))
  have hPoint (y z : ℝ) :
      (∫ᵛ x, read (A (word (y,z) x)) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = G (-z,y) := by
    have hRead : Measurable (fun x => F ((-z,y),x)) :=
      (hF.comp (continuous_const.prodMk continuous_id)).measurable
    exact finiteWindowLift_ordinary_quarterTurn_fieldPair w hL B hB r hf β o (y,z) read
      hRead (hBound (-z,y))
  simp_rw [hPoint]
  exact auxiliaryCentre_integral_quarterTurn B G hG _ hNorm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
