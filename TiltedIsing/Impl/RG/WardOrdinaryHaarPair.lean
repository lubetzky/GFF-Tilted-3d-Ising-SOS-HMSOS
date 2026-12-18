-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoreLift
import all TiltedIsing.Impl.RG.ReferencePlanarRestoredProductPair
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import TiltedIsing.Impl.RG.ReferencePlanarHistoryHaarPin
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference.Packet7R1

/-- Restore only the ordinary inputs of a coefficient product. A bounded
joint test uses the original absolute root positions and one Haar
translation for each ordinary child. -/
theorem wardCoefficientProduct_pair_of_ordinaryHaar
    {r : ℕ} (T : ℝ) [Fact (0 < T)] (root : Fin (r+1)) {f src : Fin (r+1) → ℕ}
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (F : (∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    let V i := if i = root then U i else referenceUV_restoreCoefficient T (U i)
    let G := ReferenceUVSquareTorus T
    let I := {i : Fin (r+1) // i ≠ root}
    let lift (z : I → G) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) i :=
      if hi : i ≠ root then referenceUV_restoreLift T (z ⟨i,hi⟩,y i) else y i
    let sign (z : I → G) (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) :=
      ∏ i : I, referenceUV_liftSign (referenceUV_restoreLiftImages T (z i,y i.val))
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ z, F (lift z y) * sign z y ∂Measure.pi (fun _ : I => (volume : Measure G)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  classical
  intro V G I lift sign
  have hT : 0 < T := Fact.out
  let Y (i : Fin (r+1)) := (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let M := ContinuousLinearMap.mul ℝ ℂ
  let A : ℂ := (T : ℂ)^2
  let V' (i : Fin (r+1)) := if i = root then A • U i else V i
  let lift' (i : Fin (r+1)) (p : G × Y i) :=
    if i = root then p.2 else referenceUV_restoreLift T p
  let sign' (i : Fin (r+1)) (p : G × Y i) :=
    if i = root then (1 : ℂ) else referenceUV_liftSign (referenceUV_restoreLiftImages T p)
  have hA : (volume : Measure G).real Set.univ = T^2 := by
    rw [measureReal_def, referenceUV_squareTorus_haarArea T hT, ENNReal.toReal_ofReal (sq_nonneg T)]
  have instV (i : Fin (r+1)) : IsFiniteMeasure (V i).variation := by
    by_cases hi : i = root
    · simpa only [V, hi, ite_true] using (inferInstance : IsFiniteMeasure (U i).variation)
    · simpa only [V, hi, ite_false] using
        (isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i)))
  have instV' (i : Fin (r+1)) : IsFiniteMeasure (V' i).variation := by
    by_cases hi : i = root
    · simp only [V', hi, ite_true, VectorMeasure.variation_smul]
      infer_instance
    · simpa only [V', hi, ite_false] using instV i
  have hLift (i : Fin (r+1)) : Measurable (lift' i) := by
    by_cases hi : i = root
    · simpa only [lift', hi, ite_true] using (measurable_snd : Measurable (Prod.snd : G × Y i → Y i))
    · simpa only [lift', hi, ite_false] using (referenceUV_restoreLift_measurable (I := Fin (f i) ⊕ Fin (src i)) T)
  have hSign (i : Fin (r+1)) : Measurable (sign' i) := by
    by_cases hi : i = root
    · simp only [sign', hi, ite_true, measurable_const]
    · simpa only [sign', hi, ite_false, Function.comp_def] using
        ((measurable_of_countable referenceUV_liftSign).comp
          (referenceUV_restoreLiftImages_measurable (I := Fin (f i) ⊕ Fin (src i)) T))
  have hSign₁ (i : Fin (r+1)) (p : G × Y i) : ‖sign' i p‖ = 1 := by
    by_cases hi : i = root
    · simp only [sign', hi, ite_true, norm_one]
    · simp only [sign', hi, ite_false]
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages T p))
  have hPair (i : Fin (r+1)) (a : Y i → ℂ) (ha : Measurable a) (ha₁ : ∀ y, ‖a y‖ ≤ 1) :
      (∫ᵛ y, a y ∂[M; V' i]) =
        ∫ᵛ y, (∫ z : G, a (lift' i (z,y)) * sign' i (z,y)) ∂[M; U i] := by
    by_cases hi : i = root
    · simp only [V', lift', sign', hi, ite_true, mul_one, integral_const, hA, Complex.real_smul,
        Complex.ofReal_pow]
      exact coefficientPair_complex_smul (U i) A a ha 1 ha₁
    · simpa only [V', V, lift', sign', hi, ite_false] using
        referenceUV_restoreCoefficient_complexPair T (U i) a ha 1 ha₁
  have hScaled : referenceUV_coefficientProduct V' = A • referenceUV_coefficientProduct V := by
    haveI : IsFiniteMeasure (referenceUV_coefficientProduct V').variation :=
      referenceUV_coefficientProduct_finite _
    haveI : IsFiniteMeasure (referenceUV_coefficientProduct V).variation :=
      referenceUV_coefficientProduct_finite _
    haveI : IsFiniteMeasure (A • referenceUV_coefficientProduct V).variation := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    apply coefficientMeasure_ext_of_separated
    intro a ha hb
    let P (y : ∀ i, Y i) := ∏ i, a i (y i)
    have hP : Measurable P := Finset.measurable_prod _ (fun i _ => (ha i).comp (measurable_pi_apply i))
    have hP₁ (y : ∀ i, Y i) : ‖P y‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hb i (y i))
    have hInt (i : Fin (r+1)) : (V i).Integrable (a i) :=
      Integrable.of_bound (ha i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb i))
    have hInt' (i : Fin (r+1)) : (V' i).Integrable (a i) :=
      Integrable.of_bound (ha i).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hb i))
    change (∫ᵛ y, P y ∂[M; referenceUV_coefficientProduct V']) =
      ∫ᵛ y, P y ∂[M; A • referenceUV_coefficientProduct V]
    rw [coefficientPair_complex_smul _ A P hP 1 hP₁,
      referenceUV_pair_const_mul _ P (referenceUV_coefficientProduct_integrable V a hInt) A]
    unfold P
    rw [referenceUV_coefficientProduct_pair _ _ hInt', referenceUV_coefficientProduct_pair _ _ hInt]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    simp only [V', V, ite_true]
    rw [coefficientPair_complex_smul (U root) A (a root) (ha root) 1 (hb root),
      referenceUV_pair_const_mul _ _ (by simpa only [V, ite_true] using hInt root)]
    rw [mul_assoc]
    apply congrArg₂ (· * ·) rfl
    apply congrArg₂ (· * ·) rfl
    apply Finset.prod_congr rfl
    intro i hi
    simp only [V', (Finset.ne_of_mem_erase hi), ite_false]
  letI := referenceUV_coefficientProduct_finite V
  have h := coefficientProduct_pair_of_Haar U V' lift' hLift sign' hSign hSign₁ hPair F hF B hB
  dsimp only at h
  rw [hScaled, coefficientPair_complex_smul _ A F hF B hB,
    referenceUV_pair_const_mul _ F
      (Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hB))] at h
  let Z (z : I → G) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i,hi⟩ else 0
  let φ (y : ∀ i, Y i) (z : Fin (r+1) → G) :=
    F (fun i => lift' i (z i,y i)) * ∏ i, sign' i (z i,y i)
  have hφ (y : ∀ i, Y i) : Measurable (φ y) := by
    refine (hF.comp (Measurable.of_eval fun i => (hLift i).comp
      ((measurable_pi_apply i).prodMk measurable_const))).mul ?_
    exact Finset.measurable_prod _ fun i _ =>
      (hSign i).comp ((measurable_pi_apply i).prodMk measurable_const)
  have hφB (y : ∀ i, Y i) (z : Fin (r+1) → G) : ‖φ y z‖ ≤ B := by
    simp only [φ, norm_mul, norm_prod, hSign₁, Finset.prod_const_one, mul_one]
    exact hB _
  have hpin (y : ∀ i, Y i) :
      (∫ z, φ y z ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure G))) =
        A * ∫ z : I → G, φ y (Z z) ∂Measure.pi (fun _ : I => (volume : Measure G)) := by
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => G) root
    let E' := MeasurableEquiv.piCongrLeft (fun _ : I => G) (finSuccAboveEquiv root)
    let m := Measure.pi (fun _ : Fin r => (volume : Measure G))
    have hE := (measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) =>
      (volume : Measure G)) root).symm E
    have hE' := measurePreserving_piCongrLeft (fun _ : I => (volume : Measure G))
      (finSuccAboveEquiv root)
    have hInt : Integrable (φ y ∘ E.symm) ((volume : Measure G).prod m) :=
      Integrable.of_bound ((hφ y).comp E.symm.measurable).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun p => hφB _ _)
    rw [← hE.integral_comp']
    change (∫ z, (φ y ∘ E.symm) z ∂(volume : Measure G).prod m) = _
    rw [integral_prod _ hInt]
    have hRoot (t : G) (z : Fin r → G) : φ y (E.symm (t,z)) = φ y (Z (E' z)) := by
      have ht (i : Fin (r+1)) (hi : i ≠ root) : E.symm (t,z) i = Z (E' z) i := by
        obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
        have hk : root.succAbove k ≠ root := Fin.succAbove_ne _ _
        have he : (finSuccAboveEquiv root) k = ⟨_, hk⟩ := rfl
        rw [show Z (E' z) (root.succAbove k) = E' z ⟨_,hk⟩ from dite_eq_left hk, ← he]
        dsimp only [E']
        rw [MeasurableEquiv.piCongrLeft_apply_apply]
        simp [E]
      unfold φ
      congr 1
      · congr 1
        funext i
        by_cases hi : i = root
        · simp only [lift', hi, ite_true]
        · simp only [lift', hi, ite_false, ht i hi]
      · apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = root
        · simp only [sign', hi, ite_true]
        · simp only [sign', hi, ite_false, ht i hi]
    simp_rw [Function.comp_apply, hRoot, integral_const, hA, Complex.real_smul, Complex.ofReal_pow]
    exact congrArg (A * ·) (hE'.integral_comp' (φ y ∘ Z))
  have hRead (y : ∀ i, Y i) (z : I → G) : φ y (Z z) = F (lift z y) * sign z y := by
    unfold φ
    congr 1
    · congr 1
      funext i
      by_cases hi : i = root
      · simp [lift', lift, hi]
      · simp [lift', lift, Z, hi]
    · rw [← Finset.insert_erase (Finset.mem_univ root), Finset.prod_insert (Finset.notMem_erase _ _)]
      simp only [sign', ite_true, one_mul]
      exact (Finset.prod_subtype _ (p := fun i => i ≠ root) (fun i => by simp) _).trans
        (Finset.prod_congr rfl fun i _ => by simp [Z, i.property])
  have hReplace (y : ∀ i, Y i) :
      (∫ z, F (fun i => lift' i (z i,y i)) * ∏ i, sign' i (z i,y i)
        ∂Measure.pi (fun _ : Fin (r+1) => (volume : Measure G))) =
      A * ∫ z, F (lift z y) * sign z y ∂Measure.pi (fun _ : I => (volume : Measure G)) :=
    (hpin y).trans (congrArg (A * ·)
      (integral_congr_ae (Filter.Eventually.of_forall (hRead y))))
  simp_rw [hReplace] at h
  have hFun : (referenceUV_coefficientProduct U).Integrable
      (fun y => ∫ z : I → G, F (lift z y) * sign z y ∂Measure.pi (fun _ : I => (volume : Measure G))) := by
    haveI : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
      referenceUV_coefficientProduct_finite _
    have hMeas : Measurable (fun p : (∀ i, Y i) × (I → G) => φ p.1 (Z p.2)) := by
      have hZ : Measurable Z := Measurable.of_eval fun i => by
        by_cases hi : i ≠ root
        · have he (z : I → G) : Z z i = z ⟨i,hi⟩ := dif_pos hi
          simpa only [he] using (measurable_pi_apply (⟨i,hi⟩ : I) :
            Measurable fun z : I → G => z ⟨i,hi⟩)
        · have he (z : I → G) : Z z i = 0 := dif_neg hi
          simpa only [he] using (measurable_const : Measurable fun _ : I → G => (0 : G))
      have hArg (i : Fin (r+1)) :
          Measurable (fun p : (∀ i, Y i) × (I → G) => (Z p.2 i, p.1 i)) :=
        ((measurable_pi_apply i).comp (hZ.comp measurable_snd)).prodMk
          ((measurable_pi_apply i).comp measurable_fst)
      exact (hF.comp (Measurable.of_eval fun i => (hLift i).comp (hArg i))).mul
        (Finset.measurable_prod _ fun i _ => (hSign i).comp (hArg i))
    refine Integrable.of_bound
      (by simpa only [hRead] using hMeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (B * (Measure.pi (fun _ : I => (volume : Measure G))).real Set.univ) ?_
    filter_upwards with y
    simp_rw [← hRead]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => hφB y (Z z))
  rw [referenceUV_pair_const_mul _ _ hFun A] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hT.ne') : A ≠ 0) h

end TiltedIsing.Impl.RG.Weak51.WardMerger
