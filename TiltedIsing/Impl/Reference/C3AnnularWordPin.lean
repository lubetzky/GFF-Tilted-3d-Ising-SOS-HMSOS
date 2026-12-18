-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularHaarPin
public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusFourierTestMap
import all TiltedIsing.Impl.Reference.C3AnnularTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Signed Fourier tests under the wrapped change of pin -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem rawPhase_add (L : ℝ) (k : ℤ × ℤ) (x y : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L k (x+y) =
      referenceDensityTorusRawFourierPhase L k x + referenceDensityTorusRawFourierPhase L k y := by
  simp only [referenceDensityTorusRawFourierPhase, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem rawPhase_neg (L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L k (-x) =
      -referenceDensityTorusRawFourierPhase L k x := by
  simp [referenceDensityTorusRawFourierPhase]
  ring

/-- Translate a spatial field probe in its original black or white
phase convention. -/
theorem packet7C3_positionFieldVector_translate
    (L : ℝ) (hL : 0 < L) (M : ℕ) (ω b : Bool) (x y : ℝ × ℝ) :
    referenceUV_positionFieldVector L hL M ω b (x + y) =
      packet7C3Translation L hL M y (referenceUV_positionFieldVector L hL M ω b x) := by
  unfold referenceUV_positionFieldVector
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true,
    translation_black, translation_white, smul_smul, referenceUV_positionProbe,
    neg_add, rawPhase_add, rawPhase_neg, Complex.exp_add]
  all_goals
    split_ifs <;> try simp only [zero_mul, zero_smul]
    congr 1
    ring

private theorem probe_add_image (L : ℝ) (hL : 0 < L) (M : ℕ) (ω : Bool)
    (x : ℝ × ℝ) (n : ℤ × ℤ) (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    referenceUV_positionProbe L hL M ω (x + referenceUV_imageDisplacement L n) i =
      referenceDensityTorusImageSign n * referenceUV_positionProbe L hL M ω x i := by
  unfold referenceUV_positionProbe
  simp only [referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image L hL]
  split_ifs
  · ring
  · rw [mul_zero]

/-- Changing a lift multiplies either field probe by the same real
antiperiodic sign. -/
theorem packet7C3_positionFieldVector_add_image
    (L : ℝ) (hL : 0 < L) (M : ℕ) (ω b : Bool) (x : ℝ × ℝ) (n : ℤ × ℤ) :
    referenceUV_positionFieldVector L hL M ω b (x + referenceUV_imageDisplacement L n) =
      referenceDensityTorusImageSign n • referenceUV_positionFieldVector L hL M ω b x := by
  have hneg : -referenceUV_imageDisplacement L n = referenceUV_imageDisplacement L (-n) := by
    simp [referenceUV_imageDisplacement]
  unfold referenceUV_positionFieldVector
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, neg_add, hneg,
    probe_add_image, referenceDensityTorusImageSign_neg, smul_smul]

/-- The signed change of pin of a surviving Fourier test produces the
translation phase at the actual pinned occurrence. Source slots carry
no antiperiodic character. -/
theorem packet7C3_wrapped_wordPin
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) {q : ℕ}
    (u : Finset (Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    (β : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q)
    (x : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :
    let a := referenceUV_wrapImages L j x
    let y := referenceUV_wrapReanchor L j x
    let G := referenceUV_exteriorCoefficientTest u β
      (fun b => referenceUV_positionFieldVector L hL M b.1 b.2) (fun _ _ => 1)
    G y = referenceUV_liftSign a *
      ((∏ i ∈ u, packet7C3TranslationWeight L hL M (-x j) i) * G x) := by
  intro a y G
  have hy (i : Fin u.card) :
      y (.inl i) = x (.inl i) + -x j + referenceUV_imageDisplacement L (a (.inl i)) := by
    rw [← sub_eq_add_neg]
    exact referenceUV_wrapReanchor_apply_eq_add_image L j x (.inl i)
  unfold G referenceUV_exteriorCoefficientTest
  simp only [Finset.prod_const_one, one_mul]
  simp_rw [hy, packet7C3_positionFieldVector_add_image, AlternatingMap.map_smul_univ,
    packet7C3_positionFieldVector_translate]
  let V (i : Fin u.card) := referenceUV_positionFieldVector L hL M (β i).1 (β i).2 (x (.inl i))
  have hw : (ExteriorAlgebra.ιMulti ℂ u.card) (fun i => packet7C3Translation L hL M (-x j) (V i)) =
    ExteriorAlgebra.map (packet7C3Translation L hL M (-x j)) (ExteriorAlgebra.ιMulti ℂ u.card V) :=
    (ExteriorAlgebra.map_apply_ιMulti _ V).symm
  rw [hw]
  simp only [map_smul, smul_eq_mul, packet7C3Translation, initialEndpoint_diagonal_coordinate,
    referenceUV_liftSign]
  rfl

private theorem translationWeight_add_image (L : ℝ) (hL : 0 < L) (M : ℕ)
    (x : ℝ × ℝ) (n : ℤ × ℤ)
    (i : Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M))) :
    packet7C3TranslationWeight L hL M (x + referenceUV_imageDisplacement L n) i =
      referenceDensityTorusImageSign n * packet7C3TranslationWeight L hL M x i := by
  unfold packet7C3TranslationWeight
  split_ifs
  · exact referenceTorus_rawPhase_add_image L hL _ n x
  · have hn : -referenceUV_imageDisplacement L n = referenceUV_imageDisplacement L (-n) := by
      simp [referenceUV_imageDisplacement]
    rw [← rawPhase_neg, ← rawPhase_neg, neg_add, hn]
    simp only [referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image L hL,
      referenceDensityTorusImageSign_neg]

/-- On an even surviving word the absolute lift of the pin is immaterial.
The individual generator phases are antiperiodic and their product is periodic. -/
theorem packet7C3_wordPhase_add_image_of_even
    (L : ℝ) (hL : 0 < L) (M : ℕ) (x : ℝ × ℝ) (n : ℤ × ℤ)
    (u : Finset (Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M)))) (hu : Even u.card) :
    (∏ i ∈ u, packet7C3TranslationWeight L hL M (x + referenceUV_imageDisplacement L n) i) =
      ∏ i ∈ u, packet7C3TranslationWeight L hL M x i := by
  simp_rw [translationWeight_add_image]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  obtain ⟨j, hj⟩ := hu
  rw [show u.card = 2*j by omega, pow_mul, referenceUV_imageSign_sq, one_pow, one_mul]

/-- At an even exterior word the phase of the signed torus readout
agrees with the phase in the wrapped spatial test. -/
theorem packet7C3_wordPhase_eq_markPinPhase_of_even
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (x : ℝ × ℝ)
    (u : Finset (Fin (2*Fintype.card (ReferenceDensityTorusFieldMode L hL M)))) (hu : Even u.card) :
    (∏ i ∈ u, packet7C3TranslationWeight L hL M (-x) i) =
      packet7C3MarkPinPhase L hL M u (referenceUV_toSquareTorus L x) := by
  let y := referenceUV_squareCellLift L (referenceUV_toSquareTorus L x)
  have hs (a : ℝ × ℝ) : referenceUV_toSquareTorus L (-a) = -referenceUV_toSquareTorus L a :=
    Prod.ext (AddCircle.coe_neg L) (AddCircle.coe_neg L)
  have hq : referenceUV_toSquareTorus L (-x) = referenceUV_toSquareTorus L (-y) := by
    rw [hs, hs, referenceUV_squareCellLift_quotient]
  have he := referenceUV_add_image_of_quotient_eq L (-y) (-x) hq
  let n := referenceUV_liftImageIndex L (-y) (-x)
  calc
    _ = ∏ i ∈ u, packet7C3TranslationWeight L hL M (-y + referenceUV_imageDisplacement L n) i :=
      congrArg (fun a => ∏ i ∈ u, packet7C3TranslationWeight L hL M a i) he
    _ = _ := packet7C3_wordPhase_add_image_of_even L hL M (-y) n u hu

end TiltedIsing.Impl.Reference
