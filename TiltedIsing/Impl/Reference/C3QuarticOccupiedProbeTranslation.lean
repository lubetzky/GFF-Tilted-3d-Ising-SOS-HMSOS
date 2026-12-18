-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSlowProbeMass
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalRootedBound
import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
import all TiltedIsing.Impl.Reference.C3AnnularWordPin
public import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Translation of the slow probes on the retained Fourier carrier -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock SiteCluster GMT20Parameters

/-- The character of a common translation on an interleaved slow
generator. Even indices have the black occurrence's Fourier phase. -/
@[expose] noncomputable def packet7C3SlowTranslationWeight (c L T : ℝ)
    (y : ℝ × ℝ) (k : Fin (2*irDim c L)) : ℂ :=
  let i : Fin (irDim c L) := ⟨k.val / 2, by have := k.isLt; omega⟩
  let n := ((irEquiv c L).symm i).1.val
  Complex.exp (referenceDensityTorusRawFourierPhase T n (if k.val % 2 = 0 then y else -y))

/-- The two interleaved entries of a mode have opposite character
exponents, with the same adapted Fourier label. -/
theorem packet7C3SlowTranslationWeight_phiIdx (c L T : ℝ)
    (y : ℝ × ℝ) (i : Fin (irDim c L)) (p : Bool) :
    packet7C3SlowTranslationWeight c L T y (phiIdx' i p) =
      Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val
        (if p then -y else y)) := by
  have hi : (⟨(phiIdx' i p).val / 2, by have := (phiIdx' i p).isLt; omega⟩ :
      Fin (irDim c L)) = i := by
    apply Fin.ext
    cases p <;> simp only [phiIdx', Bool.false_eq_true, ite_false, ite_true] <;> omega
  unfold packet7C3SlowTranslationWeight
  dsimp only
  rw [hi]
  cases p
  · have hp : (phiIdx' i false).val % 2 = 0 := by
      change (2*i.val+0) % 2 = 0
      omega
    simp only [ite_eq_left hp, Bool.false_eq_true, ite_false]
  · have hp : (phiIdx' i true).val % 2 ≠ 0 := by
      change (2*i.val+1) % 2 ≠ 0
      omega
    simp only [ite_eq_right hp, ite_true]

/-- A local kinetic pair has zero total momentum under a common
translation, regardless of which adapted mode supplies the pair. -/
theorem packet7C3SlowTranslationWeight_pairSet
    (c L T : ℝ) (y : ℝ × ℝ) (i : Fin (irDim c L)) :
    (∏ k ∈ pairSet i, packet7C3SlowTranslationWeight c L T y k) = 1 := by
  classical
  have h : phiIdx' i false ≠ phiIdx' i true := by
    intro he
    have hv := congrArg Fin.val he
    simp [phiIdx'] at hv
  rw [pairSet, Finset.prod_pair h, packet7C3SlowTranslationWeight_phiIdx,
    packet7C3SlowTranslationWeight_phiIdx]
  simp only [Bool.false_eq_true, ite_false, ite_true, ← Complex.exp_add, rawPhase_neg, add_neg_cancel,
    Complex.exp_zero]

/-- A local quartic has the product of two neutral mode pairs. -/
theorem packet7C3SlowTranslationWeight_quadSet
    (c L T : ℝ) (y : ℝ × ℝ) {i j : Fin (irDim c L)} (hij : i ≠ j) :
    (∏ k ∈ quadSet i j, packet7C3SlowTranslationWeight c L T y k) = 1 := by
  classical
  have hUnion : quadSet i j = pairSet i ∪ pairSet j := by
    ext k
    simp only [quadSet, pairSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hDisjoint : Disjoint (pairSet i) (pairSet j) := by
    rw [Finset.disjoint_left]
    intro k hi hj
    simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hi hj
    have hv : i.val ≠ j.val := fun he => hij (Fin.ext he)
    rcases hi with rfl | rfl <;> rcases hj with hj | hj <;>
      have hk := congrArg Fin.val hj <;>
      simp only [phiIdx', Bool.false_eq_true, ite_false, ite_true] at hk <;> omega
  rw [hUnion, Finset.prod_union hDisjoint, packet7C3SlowTranslationWeight_pairSet,
    packet7C3SlowTranslationWeight_pairSet, mul_one]

private theorem retainedProbe_phase_add (T : ℝ) (n : ℤ × ℤ) (p : Bool)
    (x y : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase T n (if p then x+y else -(x+y)) =
      referenceDensityTorusRawFourierPhase T n (if p then x else -x) +
        referenceDensityTorusRawFourierPhase T n (if p then y else -y) := by
  cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true, neg_add, rawPhase_add]

private theorem slowTranslation_apply_phiPart (c L T : ℝ)
    (i : Fin (irDim c L)) (p : Bool) (y : ℝ × ℝ) :
    gaussianDiagonalScale (packet7C3SlowTranslationWeight c L T y)
        (phiPart (phiIdx i (!p))) =
      Complex.exp (referenceDensityTorusRawFourierPhase T ((irEquiv c L).symm i).1.val
        (if p then y else -y)) • phiPart (phiIdx i (!p)) := by
  funext k
  simp only [gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, phiPart_phiIdx_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hk : k.val = (phiIdx i (!p)).val
  · have hk' : k = phiIdx' i (!p) := Fin.ext hk
    simp only [ite_eq_left hk, mul_one]
    rw [hk', packet7C3SlowTranslationWeight_phiIdx]
    cases p <;> rfl
  · simp only [ite_eq_right hk, mul_zero]

/-- Translating the actual retained position vector multiplies its
slow Fourier coordinates by their own characters. -/
theorem packet7C3SlowProbe_translate
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (x y : ℝ × ℝ) :
    phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β (x+y))) =
      gaussianDiagonalScale (packet7C3SlowTranslationWeight c L T y)
        (phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x))) := by
  have hφ (i : Fin (irDim c L)) (p : Bool) :
      phiGen (shiftGen (Pi.single (phiIdx i p) 1)) = phiPart (phiIdx i p) := by
    rw [← phiGen_single]
    exact congrArg Prod.snd (split_shift_phiIdx i p)
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul, hφ, slowTranslation_apply_phiPart]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : decide (i.2 = 1) = β.1
  · simp only [ite_eq_left hi, Equiv.symm_apply_apply]
    rw [retainedProbe_phase_add, Complex.exp_add]
    simp only [smul_smul]
    congr 1
    ring
  · simp only [ite_eq_right hi, zero_smul]

/-- Shifting an individual surviving field by an image multiplies its
actual retained probe by the antiperiodic sign. -/
theorem packet7C3SlowProbe_add_image
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) (γ : ℤ × ℤ) :
    phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β
        (x + referenceUV_imageDisplacement T γ))) =
      referenceDensityTorusImageSign γ • phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x)) := by
  have hNeg : -(x + referenceUV_imageDisplacement T γ) =
      -x + referenceUV_imageDisplacement T (-γ) := by
    simp only [referenceUV_imageDisplacement, neg_add, Prod.neg_mk, Prod.fst_neg,
      Prod.snd_neg, Int.cast_neg, mul_neg]
  have hPhase (n : ℤ × ℤ) :
      Complex.exp (referenceDensityTorusRawFourierPhase T n
        (if β.2 then x + referenceUV_imageDisplacement T γ else
          -(x + referenceUV_imageDisplacement T γ))) =
        referenceDensityTorusImageSign γ *
          Complex.exp (referenceDensityTorusRawFourierPhase T n (if β.2 then x else -x)) := by
    by_cases h : β.2
    · simp only [ite_eq_left h, referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image T hT]
    · simp only [ite_eq_right h, hNeg]
      simp only [referenceUV_imageDisplacement, referenceTorus_rawPhase_add_image T hT,
        referenceDensityTorusImageSign_neg]
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul, Finset.smul_sum, hPhase]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : decide (i.2 = 1) = β.1
  · simp only [ite_eq_left hi, smul_smul]
    congr 1
    ring
  · simp only [ite_eq_right hi, zero_smul, smul_zero]

/-- For a common translation, the surviving wedge of a fixed exterior
coordinate carries the product of its Fourier characters. -/
theorem packet7C3OccupiedSlowWedge_coord_translate
    (c L T : ℝ) (a : ℂ) (u : Finset (Fin (2*irDim c L)))
    (β : Fin u.card → Bool × Bool) (x : Fin u.card → ℝ × ℝ) (y : ℝ × ℝ) :
    let E (i : Fin u.card) (p : ℝ × ℝ) := phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) p))
    (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (fun i => E i (x i+y))) =
      (∏ j ∈ u, packet7C3SlowTranslationWeight c L T y j) *
        (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (fun i => E i (x i))) := by
  intro E
  have h (i : Fin u.card) : E i (x i+y) =
      gaussianDiagonalScale (packet7C3SlowTranslationWeight c L T y) (E i (x i)) :=
    packet7C3SlowProbe_translate c L T a (β i) (x i) y
  simp_rw [h]
  let G := gaussianDiagonalScale (packet7C3SlowTranslationWeight c L T y)
  let V (i : Fin u.card) := E i (x i)
  change (monomialBasis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card (G ∘ V)) = _
  rw [← ExteriorAlgebra.map_apply_ιMulti]
  exact initialEndpoint_diagonal_coordinate _ _ _

end TiltedIsing.Impl.Reference
