-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedVertices
public import TiltedIsing.Impl.RG.FiniteWindowStagedTranslationMeasure
import TiltedIsing.Impl.RG.WardPinnedProductPair
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing

/-! # Signed Haar pairing with prescribed ordinary slots -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Tests with the field image sign pair against the selected vertex measures
by integrating absolute positions over the ordinary shifts. -/
theorem stagedVertexMeasure_pair_eq_ordinaryShifts_of_imageSigns
    (w : Window) {r p : ℕ} (tt : Fin r → StagedTerm w) (o : Fin p ↪ Fin r)
    (F : (∀ i, Pos (tt i).f 0) → ℂ) (hF : Measurable F) (B : ℝ)
    (hB : ∀ y, ‖F y‖ ≤ B)
    (hImage : ∀ (y : ∀ i, Pos (tt i).f 0) (k : ∀ i, Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement (stagedTorus w) (k i l)) =
        (∏ i, referenceUV_liftSign (k i)) * F y) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let ord (i : Fin r) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (stagedVertexMeasure tt ord)]) =
      ∫ᵛ y, (∫ a : Fin p → ReferenceUVSquareTorus T,
        F (fun i l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o a i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (fun i => (tt i).kernel)] := by
  classical
  intro T ord
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let G := ReferenceUVSquareTorus T
  let X (i : Fin r) := Pos (tt i).f 0
  let μ (i : Fin r) := (tt i).kernel
  let ν := stagedVertexMeasure tt ord
  let m (i : Fin r) : Measure G :=
    @ite (Measure G) (i ∈ Set.range o) (Classical.propDecidable _) volume (Measure.dirac 0)
  let R (i : Fin r) (z : G × X i) :=
    if i ∈ Set.range o then referenceUV_restoreLift T z else z.2
  let k (i : Fin r) (z : G × X i) : Fin (tt i).f ⊕ Fin 0 → ℤ × ℤ :=
    if i ∈ Set.range o then referenceUV_restoreLiftImages T z else 0
  let s (i : Fin r) (z : G × X i) := referenceUV_liftSign (k i z)
  letI : ∀ i, IsFiniteMeasure (m i) := fun i => by
    dsimp only [m]
    split <;> infer_instance
  letI : ∀ i, IsFiniteMeasure (μ i).variation := fun i => (tt i).finite_variation
  letI : ∀ i, IsFiniteMeasure (ν i).variation := stagedVertexMeasure_finite tt ord
  have hR (i : Fin r) : Measurable (R i) := by
    unfold R
    split
    · exact referenceUV_restoreLift_measurable T
    · exact measurable_snd
  have hs (i : Fin r) : Measurable (s i) := by
    apply (measurable_of_countable (referenceUV_liftSign (f := (tt i).f) (q := 0))).comp
    unfold k
    split
    · exact referenceUV_restoreLiftImages_measurable T
    · exact measurable_const
  have hn (i : Fin r) (z : G × X i) : ‖s i z‖ = 1 := by
    simpa only [s, toReal_enorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (referenceUV_liftSign_enorm (k i z))
  have hPair (i : Fin r) (f : X i → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
      (∫ᵛ y, f y ∂[ContinuousLinearMap.mul ℝ ℂ; ν i]) =
        ∫ᵛ y, (∫ z, f (R i (z,y)) * s i (z,y) ∂m i)
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ i] := by
    by_cases hi : i ∈ Set.range o
    · simpa only [ν, stagedVertexMeasure, ord, hi, decide_true, ite_true, m, R, s, k, μ]
        using referenceUV_restoreCoefficient_complexPair T (μ i) f hf 1 hb
    · have hSign (z : G × X i) : s i z = 1 := by
        simp only [s, k, hi, ite_false]
        simp [referenceUV_liftSign, referenceDensityTorusImageSign]
      simp only [ν, stagedVertexMeasure, ord, hi, decide_false, Bool.false_eq_true, ite_false,
        m, R, hSign, μ, mul_one, integral_dirac]
  rw [WardMerger.wardCoefficientProduct_pair_of_slotMeasures m μ ν R hR s hs hn hPair F hF B hB]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with y
  let Y (z : Fin r → G) (i : Fin r) (l : Fin (tt i).f ⊕ Fin 0) :=
    y i l + referenceUV_squareCellLift T (if i ∈ Set.range o then z i else 0)
  have hY : Measurable Y := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro l
    apply measurable_const.add ((referenceUV_squareCellLift_measurable T).comp ?_)
    split
    · exact measurable_pi_apply i
    · exact measurable_const
  have hShift : MeasurePreserving (stagedOrdinaryShift o)
      (Measure.pi fun _ : Fin p => (volume : Measure G)) (Measure.pi m) := by
    convert stagedOrdinaryShift_measurePreserving o (volume : Measure G) using 2
    funext i
    by_cases hi : i ∈ Set.range o <;> simp only [m, hi, ite_true, ite_false]
  have hMap := integral_map hShift.measurable.aemeasurable (hF.comp hY).aestronglyMeasurable
    (μ := Measure.pi fun _ : Fin p => volume)
  rw [hShift.map_eq] at hMap
  refine (integral_congr_ae (.of_forall fun z => ?_)).trans (hMap.trans ?_)
  · let K (i : Fin r) := k i (z i,y i)
    have hLift : (fun i => R i (z i,y i)) =
        fun i l => Y z i l + referenceUV_imageDisplacement T (K i l) := by
      funext i l
      by_cases hi : i ∈ Set.range o
      · simpa only [R, K, k, Y, hi, ite_true] using
          referenceUV_restoreLift_apply_eq_add_image T (z i,y i) l
      · simp only [R, K, k, Y, hi, ite_false, referenceUV_squareCellLift_zero]
        simp [referenceUV_imageDisplacement]
    have hSq : (∏ i, referenceUV_liftSign (K i)) ^ 2 = 1 := by
      simp only [referenceUV_liftSign, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun l _ => referenceUV_imageSign_sq _
    change F (fun i => R i (z i,y i)) * (∏ i, referenceUV_liftSign (K i)) = F (Y z)
    rw [hLift, hImage (Y z) K, mul_comm _ (F (Y z)), mul_assoc, ← pow_two, hSq, mul_one]
  · apply integral_congr_ae
    filter_upwards with a
    change F (Y (stagedOrdinaryShift o a)) = _
    apply congrArg F
    funext i l
    by_cases hi : i ∈ Set.range o <;> simp only [Y, hi, ite_true, ite_false,
      stagedOrdinaryShift, dite_true, dite_false]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
