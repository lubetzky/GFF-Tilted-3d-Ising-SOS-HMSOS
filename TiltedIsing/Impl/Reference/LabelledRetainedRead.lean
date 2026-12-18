-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledPeriodSigns
public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftQuotient
import Mathlib.Tactic

/-! # The paired retained test for a labelled shell coefficient -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Evaluate the retained derivative lists on their original ordered
occurrences, then apply an exterior readout. -/
@[expose] noncomputable def nativeOrdinaryLabelledRetainedRead
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    {n : ℕ} (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ))
    (y : Fin n → ℝ × ℝ) : ℂ :=
  read (ExteriorAlgebra.ιMulti ℂ n
    (fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (dirs l) (y l)))

/-- Reanchoring an ordered word preserves a translation-invariant
readout when the wrap character is included. The same character
multiplies every surviving exterior coordinate. -/
theorem nativeOrdinaryLabelledRetainedRead_eq_wrap_of_translate
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    {n : ℕ} (β : Fin n → Bool × Bool) (dirs : Fin n → List (ℝ × ℝ))
    (hshift : ∀ (y : Fin n → ℝ × ℝ) (z : ℝ × ℝ),
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs (fun i => y i+z) =
        nativeOrdinaryLabelledRetainedRead c L T a read β dirs y)
    (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) (anchor : Fin n ⊕ Fin 0) :
    nativeOrdinaryLabelledRetainedRead c L T a read β dirs (y ∘ Sum.inl) =
      referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs
        (referenceUV_wrapReanchor T anchor y ∘ Sum.inl) := by
  classical
  let img := referenceUV_wrapImages T anchor y
  let u (i : Fin n) := y (.inl i) - y anchor
  let sign (i : Fin n) := referenceDensityTorusImageSign (img (.inl i))
  have hprod : referenceUV_liftSign img = ∏ i, sign i := by
    simp [referenceUV_liftSign, sign]
  have himage (i : Fin n) :
      referenceUV_wrapReanchor T anchor y (.inl i) =
        u i + referenceUV_imageDisplacement T (img (.inl i)) :=
    referenceUV_wrapReanchor_apply_eq_add_image T anchor y (.inl i)
  have htranslate : nativeOrdinaryLabelledRetainedRead c L T a read β dirs u =
      nativeOrdinaryLabelledRetainedRead c L T a read β dirs (y ∘ Sum.inl) :=
    by simpa only [u, sub_eq_add_neg, Function.comp_apply] using hshift (y ∘ Sum.inl) (-y anchor)
  have hwrap : nativeOrdinaryLabelledRetainedRead c L T a read β dirs
      (referenceUV_wrapReanchor T anchor y ∘ Sum.inl) =
      (∏ i, sign i) * nativeOrdinaryLabelledRetainedRead c L T a read β dirs u := by
    unfold nativeOrdinaryLabelledRetainedRead
    simp only [Function.comp_apply, himage, nativeOrdinaryOccurrenceJet_add_image c L T
      (Fact.out : 0 < T)]
    change read (ExteriorAlgebra.ιMulti ℂ n (fun l => sign l •
      nativeOrdinaryOccurrenceJet c L T a (β l) (dirs l) (u l))) = _
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
  rw [hprod, hwrap, ← mul_assoc, ← pow_two, ← Finset.prod_pow]
  rw [Finset.prod_eq_one (fun i _ => referenceUV_imageSign_sq _), one_mul, htranslate]

end TiltedIsing.Impl.Reference.Packet7R1
