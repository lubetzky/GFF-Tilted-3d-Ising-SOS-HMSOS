-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import TiltedIsing.Impl.Reference.NativeCoefficientJetFourier
import TiltedIsing.Impl.Reference.LabelledPeriodSigns
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import all TiltedIsing.Impl.Reference.NativeCoefficientMaskedWord
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.C3SeedRetainedFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog
import Mathlib.Tactic

/-! # Coordinates on which a restored word vanishes

A Haar-restored derivative-labelled word, in either sector, has no
coordinate off its degree, no coordinate containing a fluctuation-block
generator, and no coordinate whose retained translation character is
nontrivial. The source slots carry no fermion and no lift sign, so the
argument of the ordinary sector applies verbatim. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A restored word of even degree, in either sector, has no coordinate
with a nontrivial retained translation character. -/
theorem nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hf : Even f) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (z : ℝ × ℝ) (hz : (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) ≠ 1) :
    nativeSuccessorPairedJetCoord c L T a u β dirs U = 0 := by
  classical
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let d (l : Fin f) := (dirs l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
  let test := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β d
  let F (y : X) := test (y ∘ Sum.inl)
  obtain ⟨hm,K,hK⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β d
  have hF : Measurable F :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l))
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) = 0
  rw [referenceUV_restoreCoefficient_complexPair T U F hF K (fun x => hK (x ∘ Sum.inl))]
  have hVal (y : X) (v : ReferenceUVSquareTorus T) :
      F (referenceUV_restoreLift T (v,y)) * referenceUV_liftSign
        (referenceUV_restoreLiftImages T (v,y)) =
        test (fun l => y (.inl l) + referenceUV_squareCellLift T v) := by
    let img := referenceUV_restoreLiftImages T (v,y)
    let w := referenceUV_squareCellLift T v
    have hpos (l : Fin f) :
        referenceUV_restoreLift T (v,y) (.inl l) =
          y (.inl l) + w + referenceUV_imageDisplacement T (img (.inl l)) :=
      referenceUV_restoreLift_apply_eq_add_image T (v,y) (.inl l)
    have hWord : F (referenceUV_restoreLift T (v,y)) =
        referenceUV_liftSign img * test (fun l => y (.inl l) + w) := by
      change test (fun l => referenceUV_restoreLift T (v,y) (.inl l)) = _
      simp_rw [hpos]
      dsimp only [test, nativeOrdinaryLabelledRetainedRead]
      simp_rw [nativeOrdinaryOccurrenceJet_add_image c L T (Fact.out : 0 < T),
        AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
      rfl
    rw [hWord]
    rcases referenceUV_wrapSign_one_or_neg_one img with h | h <;>
      simpa only [img] using (show
        (referenceUV_liftSign img * test (fun l => y (.inl l) + w)) *
          referenceUV_liftSign img = test (fun l => y (.inl l) + w) by simp [h])
  have hIntegral (y : X) :
      (∫ v : ReferenceUVSquareTorus T,
        test (fun l => y (.inl l) + referenceUV_squareCellLift T v)) = 0 := by
    let G (v : ReferenceUVSquareTorus T) :=
      test (fun l => y (.inl l) + referenceUV_squareCellLift T v)
    let χ := ∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l
    let q := referenceUV_toSquareTorus T z
    have hshift (v : ReferenceUVSquareTorus T) : G (v+q) = χ * G v := by
      let x := referenceUV_squareCellLift T v + z
      have hq : referenceUV_toSquareTorus T (referenceUV_squareCellLift T (v+q)) =
          referenceUV_toSquareTorus T x := by
        rw [referenceUV_squareCellLift_quotient]
        unfold x
        have hAdd (v w : ℝ × ℝ) :
            referenceUV_toSquareTorus T (v+w) =
              referenceUV_toSquareTorus T v + referenceUV_toSquareTorus T w :=
          Prod.ext (AddCircle.coe_add T v.1 w.1) (AddCircle.coe_add T v.2 w.2)
        rw [hAdd, referenceUV_squareCellLift_quotient]
      have himg := referenceUV_add_image_of_quotient_eq T x
        (referenceUV_squareCellLift T (v+q)) hq
      change test (fun l => y (.inl l) + referenceUV_squareCellLift T (v+q)) = _
      rw [himg]
      simp_rw [← add_assoc]
      have hWrap (x₀ : Fin f → ℝ × ℝ) (k : ℤ × ℤ) :
          test (fun l => x₀ l + referenceUV_imageDisplacement T k) = test x₀ := by
        dsimp only [test, nativeOrdinaryLabelledRetainedRead]
        simp_rw [nativeOrdinaryOccurrenceJet_add_image c L T (Fact.out : 0 < T),
          AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hSign : referenceDensityTorusImageSign k ^ f = 1 := by
          obtain ⟨j,hj⟩ := hf
          rw [hj, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]
        rw [hSign, one_mul]
      rw [hWrap]
      simp_rw [x, ← add_assoc]
      exact nativeOrdinaryLabelledRetainedRead_coord_translate c L T a u f β d
        (fun l => y (.inl l) + referenceUV_squareCellLift T v) z
    have hHaar : (volume : Measure (ReferenceUVSquareTorus T)).IsAddRightInvariant := by
      change ((volume : Measure (AddCircle T)).prod volume).IsAddRightInvariant
      infer_instance
    have h := integral_add_right_eq_self (μ := (volume : Measure (ReferenceUVSquareTorus T))) G q
    rw [show (fun t => G (t+q)) = fun t => χ * G t from funext hshift, integral_const_mul] at h
    change (∫ t, G t) = 0
    apply (mul_eq_zero.mp (show (χ-1) * (∫ t, G t) = 0 by rw [sub_mul, one_mul, h, sub_self])).resolve_left
    exact sub_ne_zero.mpr hz
  simp only [hVal, hIntegral, VectorMeasure.integral_zero]

/-- A restored word, in either sector, has no coordinate containing a
fluctuation-block generator. -/
theorem nativeSuccessorPairedJetCoord_eq_zero_of_not_all_phi
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hPhi : ¬ ∀ l ∈ u, InPhiBlock l) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeSuccessorPairedJetCoord c L T a u β dirs U = 0 := by
  classical
  by_cases hDegree : f = u.card
  swap
  · have h := nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs U
      (Ne.symm hDegree)
    rwa [coord_nativeSuccessorPairedJetWord] at h
  have hw {f : ℕ} (h : f = u.card) (γ : Fin f → Bool × Bool)
      (δ : Fin f → List (Fin 2)) (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :
      (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
        (fun l => nativeOrdinaryOccurrenceJet c L T a (γ l)
          ((δ l).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)) (x (.inl l)))) = 0 := by
    subst f
    push Not at hPhi
    obtain ⟨k,hk,hblock⟩ := hPhi
    have hk' : k ∈ Set.range (u.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hk
    obtain ⟨i,hi⟩ := hk'
    rw [show TwoBlock.basis (irDim c L) =
      Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
      retainedCoordinate_eq_det (show 2 * (2 * irDim c L) = 4 * irDim c L by omega),
      Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro π _
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp only [Matrix.of_apply, hi, nativeOrdinaryOccurrenceJet, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro p _
      have hn : phiIdx (irEquiv c L p) (!(γ (π i)).2) ≠ k := by
        intro h
        apply hblock
        rw [← h]
        have hd := (irEquiv c L p).isLt
        cases (γ (π i)).2 <;>
          simp only [Bool.not_true, Bool.not_false, InPhiBlock, phiIdx, Fin.val_mk,
            Bool.false_eq_true, ite_false, ite_true] <;> omega
      simp [Pi.single_eq_of_ne hn.symm]
  unfold nativeSuccessorPairedJetCoord
  simp only [hw hDegree β dirs, VectorMeasure.integral_zero]

/-- **Support of a restored word.** A restored word of positive even
degree, in either sector, has zero coordinate on the empty set, on every
set containing a fluctuation-block generator, and on every set with a
nontrivial retained translation character. -/
theorem nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hu : u = ∅ ∨ (¬ ∀ l ∈ u, InPhiBlock l) ∨
      ¬ ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) :
    (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs U) = 0 := by
  rcases hu with rfl | hPhi | hNeutral
  · exact nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs U
      (by simp only [Finset.card_empty]; omega)
  · rw [coord_nativeSuccessorPairedJetWord]
    exact nativeSuccessorPairedJetCoord_eq_zero_of_not_all_phi c L T a u hPhi β dirs U
  · obtain ⟨z, hz⟩ := not_forall.mp hNeutral
    rw [coord_nativeSuccessorPairedJetWord]
    exact nativeSuccessorPairedJetCoord_eq_zero_of_nonneutral c L T a u hf β dirs U z hz

end TiltedIsing.Impl.Reference.Packet7R1
