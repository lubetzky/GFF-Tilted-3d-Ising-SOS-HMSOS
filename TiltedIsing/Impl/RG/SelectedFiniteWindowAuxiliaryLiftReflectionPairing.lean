-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryFieldSymmetry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftSymmetry
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftRotationPairing

/-! # Reflection of the tested auxiliary word pairing -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- A reflected torus coefficient with exchanged chirality gives exactly the
reflected auxiliary Haar pairing of the signed lifted field word. -/
theorem finiteWindowLift_ordinary_secondReflection_haarFieldPair_of_torusMap
    (w : Window) (hL : 1 ≤ w.L) (B : ℝ) (hB : 0 < B) (r : ℕ)
    {f : ℕ} (hf : Even f) (β : Fin f → Bool × Bool) (o : Slots f 0)
    (read : Alg (irDim (packet7InitialRadius w.D) B) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let A := nativeChiralReflectionAction (packet7InitialRadius_pos w.D) hB
    let β' (i : Fin f) := (!(β i).1,(β i).2)
    let word (γ : Fin f → Bool × Bool) (y : ℝ × ℝ) (x : Pos f 0) :=
      (List.ofFn fun i => field c B (γ i) (x (.inl i) + y)).prod
    let μ (γ : Fin f → Bool × Bool) := (lift w (r+1) Fin.elim0 γ o).plane
    let I := Set.Ioc (-(B/2)) (B/2)
    (∀ j : Slots f 0, ((lift w (r+1) Fin.elim0 β j).torus).map
      (fun x i => ((x i).1,-(x i).2)) = (lift w (r+1) Fin.elim0 β' j).torus) →
    Continuous (fun p : (ℝ × ℝ) × Pos f 0 => read (word β' p.1 p.2)) →
    (∃ K : ℝ, ∀ y x, ‖read (word β' y x)‖ ≤ K) →
    (∫ y in I, ∫ z in I, ∫ᵛ x, read (A (word β (y,z) x))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ β]) =
      ∫ y in I, ∫ z in I, ∫ᵛ x, read (word β' (y,z) x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ β'] := by
  intro c A β' word μ I hMap hCont ⟨K, hBound⟩
  let rot : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  let e : Pos f 0 ≃ᵐ Pos f 0 := MeasurableEquiv.piCongrRight (fun _ => rot)
  let F (p : (ℝ × ℝ) × Pos f 0) := read (word β' p.1 p.2)
  let Q := ContinuousLinearMap.mul ℝ ℂ
  let G (y : ℝ × ℝ) := ∫ᵛ x, F (y,x) ∂[Q; μ β']
  have hF : Continuous F := hCont
  have hμ : (μ β).map e = μ β' := by
    change ((lift w (r+1) Fin.elim0 β o).plane).map (fun x i => ((x i).1,-(x i).2)) =
      (lift w (r+1) Fin.elim0 β' o).plane
    simpa only [one_smul] using
      finiteWindowLift_plane_map_secondReflection_of_torus w (r+1) hL Fin.elim0 Fin.elim0 β β' 1
        (by simpa only [one_smul] using hMap) o
  have hPoint (y z : ℝ) :
      (∫ᵛ x, read (A (word β (y,z) x)) ∂[Q; μ β]) = G (y,-z) := by
    have hWord (x : Pos f 0) : A (word β (y,z) x) = word β' (y,-z) (e x) := by
      rw [show A (word β (y,z) x) =
        (List.ofFn fun i => field c B (β' i)
          ((x (.inl i) + (y,z)).1,-(x (.inl i) + (y,z)).2)).prod from
        finiteWindow_fieldWord_chiralReflection (packet7InitialRadius_pos w.D) hB β
          (fun i => x (.inl i) + (y,z))]
      apply congrArg List.prod
      apply congrArg List.ofFn
      funext i
      apply congrArg (field c B (β' i))
      exact Prod.ext rfl (neg_add _ _)
    simp_rw [hWord]
    change (∫ᵛ x, F ((y,-z),e x) ∂[Q; μ β]) = G (y,-z)
    rw [← VectorMeasure.integral_map_equiv e (fun x => F ((y,-z),x)), hμ]
  change (∫ y in I, ∫ z in I, ∫ᵛ x, read (A (word β (y,z) x)) ∂[Q; μ β]) =
    (∫ y in I, ∫ z in I, G (y,z))
  calc
    _ = (∫ y in I, ∫ z in I, G (y,-z)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      apply integral_congr_ae
      filter_upwards [] with z
      exact hPoint y z
    _ = _ := ?_
  let : IsFiniteMeasure (μ β').variation := liftPlaneFiniteVariation w hL (r+1) hf β' o
  have hContG : Continuous G := by
    apply VectorMeasure.continuous_of_dominated (bound := fun _ => K)
    · intro y
      exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro y
      exact Filter.Eventually.of_forall (hBound y)
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun x =>
        hF.comp (continuous_id.prodMk continuous_const)
  let m := (volume : Measure ℝ).restrict I
  have hReflect : MeasurePreserving rot (m.prod m) (m.prod m) :=
    (finiteWindow_auxiliaryHaar_measurePreserving B).2
  let : IsFiniteMeasure m :=
    isFiniteMeasure_restrict.mpr ((measure_Ioc_lt_top : (volume : Measure ℝ) I < ⊤).ne)
  have hInt : Integrable G (m.prod m) :=
    Integrable.of_bound hContG.aestronglyMeasurable
      (K * ‖Q‖ * (μ β').variation.real Set.univ) (Filter.Eventually.of_forall fun y =>
        VectorMeasure.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (hBound y)))
  have hIntRot := hReflect.integrable_comp_of_integrable hInt
  change (∫ y, ∫ z, G (rot (y,z)) ∂m ∂m) = ∫ y, ∫ z, G (y,z) ∂m ∂m
  rw [integral_integral (f := fun y z => G (rot (y,z))) hIntRot,
    integral_integral (f := fun y z => G (y,z)) hInt]
  exact hReflect.integral_comp' G

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
