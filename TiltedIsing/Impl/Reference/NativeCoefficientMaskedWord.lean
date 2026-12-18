-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientMaskedFourier
import all TiltedIsing.Impl.Reference.C3SeedPinnedFourier
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.SelectedOrdinaryDepthOneSupport
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusNeutral
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
import Mathlib.Tactic

/-! # Equality of square-chart paired words after the receiving projection -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock Packet7R1

private theorem retainedNeutral_sum_eq_zero
    (T : ℝ) {f : ℕ} (k : Fin f → ℤ × ℤ) (ε : Fin f → Bool)
    (h : ∀ z : ℝ × ℝ, (∏ l, Complex.exp
      (referenceDensityTorusRawFourierPhase T (k l)
        (packet7C3RetainedPhaseSign (ε l) • z))) = 1) :
    (∑ l, packet7C3RetainedPhaseSign (ε l) • referenceDensityShellMomentum T (k l)) = 0 := by
  let q := ∑ l, packet7C3RetainedPhaseSign (ε l) • referenceDensityShellMomentum T (k l)
  have hz (z : ℝ × ℝ) : Complex.exp (-Complex.I * ((q.1*z.1 + q.2*z.2 : ℝ) : ℂ)) = 1 := by
    have h' := h z
    rw [← Complex.exp_sum] at h'
    convert h' using 2
    unfold q referenceDensityTorusRawFourierPhase
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← Finset.mul_sum]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    apply congrArg ((-Complex.I) * ·)
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ => by ring))
      (Finset.sum_congr rfl (fun _ _ => by ring))
  have hπ (z : ℝ × ℝ) (hz' : q.1*z.1 + q.2*z.2 = -Real.pi) : False := by
    have H := hz z
    rw [hz', Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, mul_comm Complex.I,
      Complex.exp_pi_mul_I] at H
    norm_num at H
  apply Prod.ext
  · change q.1 = 0
    by_contra h₁
    exact hπ (-Real.pi / q.1, 0) (by simp [mul_div_cancel₀ _ h₁])
  · change q.2 = 0
    by_contra h₂
    exact hπ (0, -Real.pi / q.2) (by simp [mul_div_cancel₀ _ h₂])

private theorem receivingWardPair_eq_of_fourier
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ l, u.orderEmbOfFin rfl l = phiIdx (i l) (p l))
    (β : Fin u.card → Bool × Bool)
    (U V : VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hFourier : ∀ π : Equiv.Perm (Fin u.card),
      let F := packet7C3RetainedFourierPhase T
        (fun l => ((irEquiv c L).symm (i (π l))).1.val) (fun l => !(p (π l)))
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
        ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) :
    (∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
      ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
  classical
  let E := (a⁻¹ * ((T : ℂ)^2)⁻¹)^u.card * (∏ k, if p k then (1 : ℂ) else -1)
  let label k := (decide (((irEquiv c L).symm (i k)).2 = 1), !(p k))
  let F (π : Equiv.Perm (Fin u.card)) := packet7C3RetainedFourierPhase T
    (fun k => ((irEquiv c L).symm (i (π k))).1.val) (fun k => !(p (π k)))
  let Q (π : Equiv.Perm (Fin u.card)) x :=
    (π.sign : ℂ) * (if β = label ∘ π then F π x else 0)
  have hExpand (M : VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure M.variation] :
      (∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T M]) =
      E * ∑ π, ∫ᵛ x, Q π x
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T M] := by
    let R := referenceUV_restoreCoefficient T M
    let _ : IsFiniteMeasure R.variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ _)
    have hQ (π : Equiv.Perm (Fin u.card)) : R.Integrable (Q π) := by
      by_cases h : β = label ∘ π
      · simpa only [Q, ite_eq_left h, F] using
          (retainedPhase_integrable T _ _ R).const_mul (π.sign : ℂ)
      · simp [Q, h]
    simp only [packet7C3WardRetainedTest_eq_fourierSum c L T a u i p hu]
    change (∫ᵛ x, E * ∑ π, Q π x ∂[ContinuousLinearMap.mul ℝ ℂ; R]) = _
    rw [referenceUV_pair_const_mul _ _
      (VectorMeasure.Integrable.fun_finsetSum _ (fun π _ => hQ π)),
      VectorMeasure.integral_finsetSum _ (fun π _ => hQ π)]
  rw [hExpand U, hExpand V]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  by_cases h : β = label ∘ π
  · simp only [Q, ite_eq_left h]
    let _ : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ _)
    let _ : IsFiniteMeasure (referenceUV_restoreCoefficient T V).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le _ _)
    rw [referenceUV_pair_const_mul _ _ (retainedPhase_integrable T _ _ _),
      referenceUV_pair_const_mul _ _ (retainedPhase_integrable T _ _ _)]
    exact congrArg ((π.sign : ℂ) * ·) (hFourier π)
  · simp only [Q, ite_eq_right h, mul_zero, VectorMeasure.integral_zero]

private theorem receivingWardPair_eq_of_cast
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (i : Fin u.card → Fin (irDim c L)) (p : Fin u.card → Bool)
    (hu : ∀ l, u.orderEmbOfFin rfl l = phiIdx (i l) (p l))
    {f : ℕ} (h : f = u.card) (β : Fin f → Bool × Bool)
    (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hFourier : ∀ π : Equiv.Perm (Fin u.card),
      let F := packet7C3RetainedFourierPhase T
        (fun l => ((irEquiv c L).symm (i (π (Fin.cast h l)))).1.val)
        (fun l => !(p (π (Fin.cast h l))))
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V]) =
        ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) :
    (basis _).coord u (nativeCenteredPairedWord c L T a β V) =
      (basis _).coord u (nativeCenteredPairedWord c L T a β U) := by
  subst f
  rw [nativeCenteredPairedWord_coord, nativeCenteredPairedWord_coord]
  simp only [dite_eq_left rfl, cast_eq, eq_rec_constant]
  exact receivingWardPair_eq_of_fourier c L T a u i p hu β U V hFourier

/-- A pinned even row and its square-chart P-composed lift give the
same word on the receiving mask. The comparison mass uses the physical
lattice measure before this change of chart. -/
theorem packet7C3NativeCoefficientLift_receivingWord
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius G / 2 * L)] (a : ℂ)
    (he : Even (n+1)) (β : Fin (n+1) → Bool × Bool)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x 0 = 0) :
    let c := packet7InitialRadius G
    let T := c / 2 * L
    let U := μ.map (fun x => Sum.elim x Fin.elim0)
    let V := packet7C3SquareOccurrenceMeasure G
      (packet7C3NativeCoefficientLift G j (fun _ : Unit => n) (fun _ => μ) ())
    let Q := nativeReceivingLowModeProjection c L j
    Q (nativeOrdinaryPairedJetWord c L T a β (fun _ => []) V) =
      Q (nativeOrdinaryPairedJetWord c L T a β (fun _ => []) U) := by
  classical
  intro c T U V Q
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
  simp only [nativeOrdinaryPairedJetWord_nil]
  apply (basis _).ext_elem_iff.mpr
  intro u
  change (basis _).coord u (nativeReceivingLowModeProjection c L j
      (nativeCenteredPairedWord c L T a β V)) =
    (basis _).coord u (nativeReceivingLowModeProjection c L j
      (nativeCenteredPairedWord c L T a β U))
  simp only [nativeReceivingLowModeProjection_eq, Module.Basis.coord_apply, repr_torus]
  by_cases hMask : ∀ l ∈ u, blockMode l ∈ lowShellModes c L j
  · have hOn : (∏ k ∈ u, if blockMode k ∈ lowShellModes c L j then (1 : ℂ) else 0) = 1 :=
      Finset.prod_eq_one fun k hk => ite_eq_left (hMask k hk)
    rw [hOn, one_mul, one_mul]
    change (basis _).coord u (nativeCenteredPairedWord c L T a β V) =
      (basis _).coord u (nativeCenteredPairedWord c L T a β U)
    by_cases hPhi : ∀ l ∈ u, InPhiBlock l
    swap
    · rw [coord_nativeCenteredPairedWord_eq_zero_of_not_all_phi _ _ _ _ _ _ _ hPhi,
        coord_nativeCenteredPairedWord_eq_zero_of_not_all_phi _ _ _ _ _ _ _ hPhi]
    by_cases hDegree : n+1 = u.card
    swap
    · simp only [nativeCenteredPairedWord_coord, dite_eq_right hDegree]
    by_cases hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1
    swap
    · simp only [nativeCenteredPairedWord_coord_eq_haarNeutral c L T a u he, if_neg hNeutral]
    have hAlloc (l : Fin u.card) : ∃ i p, u.orderEmbOfFin rfl l = phiIdx i p := by
      let k := u.orderEmbOfFin rfl l
      have h := hPhi k (u.orderEmbOfFin_mem rfl l)
      obtain ⟨i, p, hi⟩ | ⟨i, p, hi⟩ := phi_or_xi k
      · exact ⟨i, p, hi⟩
      · rw [hi] at h
        cases p <;> simp only [InPhiBlock, xiIdx, Fin.val_mk, Bool.false_eq_true, ite_true,
          ite_false] at h <;> omega
    choose i p hu using hAlloc
    have hi (l : Fin u.card) : i l ∈ lowShellModes c L j := by
      simpa only [hu l, blockMode_phi] using hMask _ (u.orderEmbOfFin_mem rfl l)
    have hChar (z : ℝ × ℝ) :
        (∏ l : Fin u.card, nativeCenteredRetainedTranslation c L T z (phiIdx (i l) (p l))) = 1 := by
      rw [← hNeutral z]
      simp_rw [← hu]
      exact (Equiv.prod_comp (u.orderIsoOfFin rfl).toEquiv
        (fun l => nativeCenteredRetainedTranslation c L T z l.val)).trans
        (Finset.prod_coe_sort u (nativeCenteredRetainedTranslation c L T z))
    have hMomentum : (∑ l, packet7C3RetainedPhaseSign (!(p l)) •
        referenceDensityShellMomentum T (((irEquiv c L).symm (i l)).1.val)) = 0 := by
      apply retainedNeutral_sum_eq_zero
      intro z
      convert hChar z using 1
      apply Finset.prod_congr rfl
      intro l _
      rw [nativeCenteredRetainedTranslation_phiIdx]
      cases p l <;> simp [packet7C3RetainedPhaseSign]
    apply receivingWardPair_eq_of_cast c L T a u i p hu hDegree β U V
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
  · push Not at hMask
    obtain ⟨l, hl, hOff⟩ := hMask
    have hz : (∏ k ∈ u, if blockMode k ∈ lowShellModes c L j then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero hl (ite_eq_right hOff)
    rw [hz, zero_mul, zero_mul]

end TiltedIsing.Impl.Reference
