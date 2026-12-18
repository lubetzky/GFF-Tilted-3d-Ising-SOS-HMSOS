-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
public import TiltedIsing.Impl.Reference.C3SeedRetainedFourier
public import TiltedIsing.Impl.Reference.NativeCoefficientMaskedFourier
import all TiltedIsing.Impl.Reference.C3SeedRetainedFourier
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import TiltedIsing.Impl.Reference.C3NativeOccurrenceTransport
import Mathlib.Tactic

/-! # The signed Fourier expansion of a derivative-labelled retained coordinate -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock Packet7R1

/-- Each occurrence's derivative multiplier belongs to the mode assigned
to that occurrence by the exterior permutation. Source coordinates are
retained in the argument and carry a constant test at zero source momentum. -/
theorem nativeSuccessorJetCoordinate_eq_fourierSum
    {m : ℕ} (c L T : ℝ) (a : ℂ) (u : Finset (Fin (4 * irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ k, u.orderEmbOfFin rfl k = phiIdx (i k) (p k))
    (β : Fin u.card → Bool × Bool) (dirs : Fin u.card → List (Fin 2))
    (x : (Fin u.card ⊕ Fin m) → ℝ × ℝ) :
    let k l := (irEquiv c L).symm (i l)
    let labels l := (decide ((k l).2 = 1), !(p l))
    let F (π : Equiv.Perm (Fin u.card)) := packet7C3RetainedFourierPhase T
      (fun l => (k (π l)).1.val) (fun l => !(p (π l)))
    let D (π : Equiv.Perm (Fin u.card)) := ∏ l, nativeOrdinaryJetMultiplier (β l).2
      ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (adaptedMode T (k (π l)).1.val)
    (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
      (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (x (.inl l)))) =
      (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ l, if p l then (1 : ℂ) else -1) *
        ∑ π : Equiv.Perm (Fin u.card), (π.sign : ℂ) *
          (if β = labels ∘ π then D π * F π (fun l => x (.inl (Sum.elim id Fin.elim0 l))) else 0) := by
  classical
  intro k labels F D
  have hlen : 2 * (2 * irDim c L) = 4 * irDim c L := by omega
  rw [show TwoBlock.basis (irDim c L) =
    Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L))) from rfl,
    retainedCoordinate_eq_det hlen, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Matrix.transpose_apply, Matrix.of_apply, hu, nativeOrdinaryOccurrenceJet_apply_mode,
    retainedProbe_apply]
  by_cases hβ : β = labels ∘ π
  · rw [ite_eq_left hβ]
    have hlabel l : β l = (decide (((irEquiv c L).symm (i (π l))).2 = 1), !p (π l)) :=
      congrFun hβ l
    simp only [hlabel, ite_true]
    simp only [F, D, k, packet7C3RetainedFourierPhase, Sum.elim_inl, id_eq, hlabel, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Equiv.prod_comp π (fun l => if p l then (1 : ℂ) else -1)]
    ring
  · rw [ite_eq_right hβ, mul_zero, mul_zero]
    obtain ⟨l, hl⟩ : ∃ l, β l ≠ (labels ∘ π) l := by
      by_contra! h
      exact hβ (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (by
      have hne : β l ≠ (decide (((irEquiv c L).symm (i (π l))).2 = 1), !p (π l)) := hl
      rw [ite_eq_right hne, zero_mul]), mul_zero]

/-- Fixed-momentum transport of the signed Fourier tests also transports
the exterior coordinate with its original occurrence derivative labels. -/
theorem nativeSuccessorPairedJetCoord_eq_of_fourier
    {m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4 * irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ k, u.orderEmbOfFin rfl k = phiIdx (i k) (p k))
    (β : Fin u.card → Bool × Bool) (dirs : Fin u.card → List (Fin 2))
    (U V : VectorMeasure ((Fin u.card ⊕ Fin m) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    let F (π : Equiv.Perm (Fin u.card)) (x : (Fin u.card ⊕ Fin m) → ℝ × ℝ) :=
      packet7C3RetainedFourierPhase T
        (fun l => ((irEquiv c L).symm (i (π l))).1.val) (fun l => !(p (π l)))
        (fun l => x (.inl (Sum.elim id Fin.elim0 l)))
    (∀ π, (∫ᵛ x, F π x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
      ∫ᵛ x, F π x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) →
    nativeSuccessorPairedJetCoord c L T a u β dirs V =
      nativeSuccessorPairedJetCoord c L T a u β dirs U := by
  classical
  intro F hFourier
  let k l := (irEquiv c L).symm (i l)
  let labels l := (decide ((k l).2 = 1), !(p l))
  let D (π : Equiv.Perm (Fin u.card)) := ∏ l, nativeOrdinaryJetMultiplier (β l).2
    ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (adaptedMode T (k (π l)).1.val)
  let E := (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ l, if p l then (1 : ℂ) else -1)
  let C (π : Equiv.Perm (Fin u.card)) : ℂ :=
    (π.sign : ℂ) * (if β = labels ∘ π then D π else 0)
  have hF (π : Equiv.Perm (Fin u.card)) :
      Measurable (F π) ∧ ∀ x, ‖F π x‖ ≤ 1 := by
    constructor
    · unfold F packet7C3RetainedFourierPhase
      apply Finset.measurable_prod
      intro l _
      exact (show Continuous (fun x : ℝ × ℝ => Complex.exp
        (referenceDensityTorusRawFourierPhase T (((irEquiv c L).symm (i (π l))).1.val)
          (packet7C3RetainedPhaseSign (!(p (π l))) • x))) by
        unfold referenceDensityTorusRawFourierPhase
        fun_prop).measurable.comp (measurable_pi_apply (Sum.inl l))
    · intro x
      unfold F packet7C3RetainedFourierPhase
      rw [norm_prod]
      simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one, le_refl]
  have hExpand (M : VectorMeasure ((Fin u.card ⊕ Fin m) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure M.variation] :
      nativeSuccessorPairedJetCoord c L T a u β dirs M = E * ∑ π, C π *
        (∫ᵛ x, F π x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T M]) := by
    let R := referenceUV_restoreCoefficient T M
    let _ : IsFiniteMeasure R.variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ _)
    have hInt (π : Equiv.Perm (Fin u.card)) : R.Integrable (F π) :=
      Integrable.of_bound (hF π).1.aestronglyMeasurable 1
        (Filter.Eventually.of_forall (hF π).2)
    have hTest (x : (Fin u.card ⊕ Fin m) → ℝ × ℝ) :
        (basis _).coord u (ExteriorAlgebra.ιMulti ℂ u.card
          (fun l => nativeOrdinaryOccurrenceJet c L T a (β l)
            ((dirs l).map (![(1,0), (0,1)] : Fin 2 → ℝ × ℝ)) (x (.inl l)))) =
          E * ∑ π, C π * F π x := by
      rw [nativeSuccessorJetCoordinate_eq_fourierSum c L T a u i p hu β dirs x]
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      dsimp only [C, labels, D, F, k]
      split_ifs <;> ring
    unfold nativeSuccessorPairedJetCoord
    simp_rw [hTest]
    rw [referenceUV_pair_const_mul _ _
        (VectorMeasure.Integrable.fun_finsetSum _ (fun π _ => (hInt π).const_mul (C π))),
      VectorMeasure.integral_finsetSum _ (fun π _ => (hInt π).const_mul (C π))]
    simp_rw [referenceUV_pair_const_mul _ _ (hInt _)]
    rfl
  rw [hExpand V, hExpand U]
  simp_rw [hFourier]

/-- The selected P lift preserves each neutral receiving coordinate of an
ordinary pinned row, with every derivative label attached to its original
occurrence. -/
theorem packet7C3NativeCoefficientLift_receivingJetCoord
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)] (a : ℂ)
    (β : Fin (n+1) → Bool × Bool) (dirs : Fin (n+1) → List (Fin 2))
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x 0 = 0) :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let U := μ.map (fun x => Sum.elim x Fin.elim0)
    let V := packet7C3SquareOccurrenceMeasure G
      (packet7C3NativeCoefficientLift G j (fun _ : Unit => n) (fun _ => μ) ())
    ∀ (u : Finset (Fin (4*irDim c L))) (hDegree : n+1 = u.card)
      (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool),
      (∀ k, u.orderEmbOfFin rfl k = phiIdx (i k) (p k)) →
      (∀ k, i k ∈ lowShellModes c L j) →
      (∑ l, packet7C3RetainedPhaseSign (!(p l)) •
        referenceDensityShellMomentum T (((irEquiv c L).symm (i l)).1.val)) = 0 →
      nativeSuccessorPairedJetCoord c L T a u β dirs V =
        nativeSuccessorPairedJetCoord c L T a u β dirs U := by
  intro c T U V u hDegree i p hu hi hMomentum
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (c/2)
    (packet7C3PositionScale_pos G)).symm
  let ν := μ.map (fun x => e ∘ x)
  let _ : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hνpin : ∀ᵐ x ∂ν.variation, x 0 = 0 :=
    referencePlanar_positionMap_pin e 0 μ hpin
  let _ : IsFiniteMeasure U.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let _ : IsFiniteMeasure
      (packet7C3NativePCompositionCoefficientMeasure G j ν).variation :=
    packet7C3NativePCompositionCoefficientMeasure_finite G j ν
      (packet7C3NativePComposition_summable_of_pinned G j n ν hνpin)
  let _ : IsFiniteMeasure V.variation := by
    change IsFiniteMeasure (packet7C3SquareOccurrenceMeasure G
      (packet7C3NativePCompositionCoefficientMeasure G j ν)).variation
    unfold packet7C3SquareOccurrenceMeasure
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hCoord {f : ℕ} (h : f = u.card) (γ : Fin f → Bool × Bool)
      (δ : Fin f → List (Fin 2))
      (A B : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure A.variation] [IsFiniteMeasure B.variation]
      (hFourier : ∀ π : Equiv.Perm (Fin u.card),
        let F := packet7C3RetainedFourierPhase T
          (fun l => ((irEquiv c L).symm (i (π (Fin.cast h l)))).1.val)
          (fun l => !(p (π (Fin.cast h l))))
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T B]) =
          ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T A]) :
      nativeSuccessorPairedJetCoord c L T a u γ δ B =
        nativeSuccessorPairedJetCoord c L T a u γ δ A := by
    subst f
    apply nativeSuccessorPairedJetCoord_eq_of_fourier c L T a u i p hu γ δ A B
    intro π
    simpa only [Fin.cast_eq_self, packet7C3RetainedFourierPhase, Sum.elim_inl, id_eq] using hFourier π
  apply hCoord hDegree β dirs U V
  intro π
  let σ : Fin (n+1) ≃ Fin u.card := (finCongr hDegree).trans π
  let α (l : Fin (n+1)) := referenceTorus_labelEquiv (false, !(p (σ l)))
  have hcol (l : Fin (n+1)) : (referenceTorus_jetToLabel (α l)).2 = !(p (σ l)) :=
    congrArg Prod.snd (referenceTorus_labelEquiv.symm_apply_apply _)
  have hz : (∑ l, packet7C3RetainedPhaseSign (!(p (σ l))) •
      referenceDensityShellMomentum T (((irEquiv c L).symm (i (σ l))).1.val)) = 0 :=
    (Equiv.sum_comp σ (fun l => packet7C3RetainedPhaseSign (!(p l)) •
      referenceDensityShellMomentum T (((irEquiv c L).symm (i l)).1.val))).trans hMomentum
  simpa only [hcol, σ, Equiv.trans_apply, finCongr_apply, Function.comp_apply] using
    packet7C3NativeCoefficientLift_receivingFourier G j n L hL (i ∘ σ)
      (fun l => hi (σ l)) α μ hpin (by simpa only [hcol, Function.comp_apply] using hz)

end TiltedIsing.Impl.Reference
