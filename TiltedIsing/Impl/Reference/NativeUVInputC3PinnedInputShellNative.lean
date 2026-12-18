-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellArity
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # Native torus and wrapped plane inputs to a common shell -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The native torus children with the first position pinned. Only occupied
orders with a position contribute to the occupied-family shell. -/
@[expose] noncomputable def nativeUVC3PinnedTorusInputs
    (L a : ℝ) [Fact (0 < L)] (hL : 0 < L) (ha : 0 < a)
    (top : NativeUVC3TopDilation) (h M : ℕ) : NativeUVC3PinnedCoefficients :=
  fun r q f χ β =>
    if hp : 0 < f+q then
      if 0 < r+q then
        nativeUVC3TopCoefficient L a hL ha top h M r χ β (finSumFinEquiv.symm ⟨0, hp⟩)
      else 0
    else 0

/-- The native plane children on the same torus, with the signed wrap of
the coefficient at its first pinned position. -/
@[expose] noncomputable def nativeUVC3PinnedWrappedPlaneInputs
    (L a : ℝ) [Fact (0 < L)] (top : NativeUVC3TopDilation)
    (h M : ℕ) : NativeUVC3PinnedCoefficients :=
  fun r q f χ β =>
    if hp : 0 < f+q then
      if 0 < r+q then
        let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, hp⟩
        referenceUV_wrappedCoefficientReanchor L j
          (nativeUVC3TopPlaneCoefficient (r := r) top a h M χ β j)
      else 0
    else 0

private theorem topPlaneCoefficient_finiteVariation {r q f : ℕ} [Nonempty (Fin (r+q))]
    (a : ℝ) (ha : 0 < a) (top : NativeUVC3TopDilation) (h M : ℕ) (hM : h ≤ M)
    (χ : Fin q → Bool) (β : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (nativeUVC3TopPlaneCoefficient (r := r) top a h M χ β j).variation := by
  obtain ⟨L₀, H⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r) ha le_rfl
    top h M hM χ β j 1 zero_lt_one
  let L := max L₀ (max 1 a)
  have hside : 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL : 0 < L := zero_lt_one.trans_le hside
  letI : Fact (0 < L) := ⟨hL⟩
  have hv : Continuous (nativeUVTorusPotential L a hL ha) := by
    obtain ⟨_, _, _, _, _, _, hpot⟩ := nativeUVTorusPotential_uniformBounds_on_interval a a 0 ha
      le_rfl le_rfl
    exact (hpot a le_rfl le_rfl L hL hside).continuous
  let K := nativeUVC3TopCoefficient L a hL ha top h M r χ β j
  let P := nativeUVC3TopPlaneCoefficient (r := r) top a h M χ β j
  have hdiff : (P - K).variation univ < 1 :=
    H L hL (le_max_left _ _) a ⟨le_rfl, le_rfl⟩
  letI : IsFiniteMeasure (P - K).variation := ⟨hdiff.trans ENNReal.one_lt_top⟩
  letI : IsFiniteMeasure K.variation :=
    topCoefficient_finiteVariation L hL a ha hv top h M χ β j
  have hfin : IsFiniteMeasure ((P - K) + K).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  simpa only [sub_add_cancel] using hfin

/-- The native torus inputs have finite variation in each occupied sector. -/
theorem nativeUVC3PinnedTorusInputs_finite (L a : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (ha : 0 < a) (hv : Continuous (nativeUVTorusPotential L a hL ha))
    (top : NativeUVC3TopDilation) (h M r q f : ℕ)
    (χ : Fin q → Bool) (β : Fin f → Bool × Bool) :
    IsFiniteMeasure (nativeUVC3PinnedTorusInputs L a hL ha top h M r q f χ β).variation := by
  unfold nativeUVC3PinnedTorusInputs
  split
  · rename_i hp
    split
    · rename_i ho
      letI : Nonempty (Fin (r+q)) := ⟨⟨0, ho⟩⟩
      exact topCoefficient_finiteVariation L hL a ha hv top h M χ β (finSumFinEquiv.symm ⟨0, hp⟩)
    · rw [VectorMeasure.variation_zero]
      infer_instance
  · rw [VectorMeasure.variation_zero]
    infer_instance

/-- Each occupied wrapped plane child has finite variation at finite cutoff. -/
theorem nativeUVC3PinnedWrappedPlaneInputs_finite (L a : ℝ) [Fact (0 < L)]
    (ha : 0 < a) (top : NativeUVC3TopDilation) (h M : ℕ) (hM : h ≤ M)
    (r q f : ℕ) (χ : Fin q → Bool) (β : Fin f → Bool × Bool) :
    IsFiniteMeasure (nativeUVC3PinnedWrappedPlaneInputs L a top h M r q f χ β).variation := by
  unfold nativeUVC3PinnedWrappedPlaneInputs
  split
  · rename_i hp
    split
    · rename_i ho
      letI : Nonempty (Fin (r+q)) := ⟨⟨0, ho⟩⟩
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, hp⟩
      let P := nativeUVC3TopPlaneCoefficient (r := r) top a h M χ β j
      letI : IsFiniteMeasure P.variation := topPlaneCoefficient_finiteVariation a ha top h M hM χ β j
      exact isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j P)
    · rw [VectorMeasure.variation_zero]
      infer_instance
  · rw [VectorMeasure.variation_zero]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The common shell construction evaluated on native torus inputs is the
actual torus arity coefficient, including the native factorial normalization. -/
theorem nativeUVC3TopShellArityCoefficient_eq_pinnedInputShellArity
    {r q d : ℕ} (L a : ℝ) [Fact (0 < L)] (hL : 0 < L) (ha : 0 < a)
    (hv : Continuous (nativeUVTorusPotential L a hL ha))
    (top : NativeUVC3TopDilation) (M hi b : ℕ) (lo : ℤ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    nativeUVC3TopShellArityCoefficient (r := r) L hL top M lo hi b
        (nativeUVTorusPotential L a hL ha) χ u α j =
      nativeUVC3PinnedInputShellArity (r := r) L hL M lo hi b
        (nativeUVC3PinnedTorusInputs L a hL ha top hi M) χ u α j := by
  classical
  unfold nativeUVC3TopShellArityCoefficient nativeUVC3PinnedInputShellArity
  refine Finset.sum_congr rfl fun S _ => ?_
  let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
  let ι := (Fintype.equivFin S.val).symm
  let F (i : Fin (Fintype.card S.val)) := (ι i).val.2.val
  let Q (i : Fin (Fintype.card S.val)) := layout.sourceOrder (ι i)
  by_cases ho : ∀ i, 0 < F i + Q i ∧ Even (F i)
  · have H := nativeUVC3TopShellBlockContraction_eq_pinnedInputShellBlock L a hL ha hv
      top M (M+1) hi lo S.val layout χ u α ho
    dsimp only at H
    rw [H]
    apply congrArg (fun μ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ =>
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j μ)
    apply congrArg (nativeUVC3PinnedInputShellBlock L hL (M+1) lo hi S.val layout u α)
    funext β i
    have hd := (ho i).1
    have hr := layout.occupied (ι i)
    unfold nativeUVC3PinnedTorusInputs
    rw [dite_eq_left hd, ite_eq_left hr]
  · unfold nativeUVC3TopShellBlockContraction nativeUVC3PinnedInputShellBlock
    dsimp only
    rw [dite_eq_right ho, ite_eq_right ho]

end TiltedIsing.Impl.Reference
