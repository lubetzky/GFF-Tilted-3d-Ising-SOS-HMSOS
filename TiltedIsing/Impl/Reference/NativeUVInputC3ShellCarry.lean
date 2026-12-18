-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedShell
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarry
import TiltedIsing.Impl.RG.TruncatedExpectationExternalPartition
import TiltedIsing.Impl.RG.FirstTreesUnbalancedChoices
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Signed carry subtraction for the transported C.3 restart -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Dimers

private theorem placedCumulant_eq_of_all_retained
    {b d t : ℕ} {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ)
    (C C' : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ)
    (hκ : ∀ i j, (κ i j).isSome) :
    gaussianCovarianceJointCumulant C (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)) =
    gaussianCovarianceJointCumulant C' (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)) := by
  classical
  let X := fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)
  have hX (i : Fin b) : X i ∈ Submodule.span ℂ (gaussianExternalWordsOn ∅) := by
    unfold X referenceUV_torusPlacedWord
    apply gaussianExternalWordsOn_monomial
    intro l
    have hl := hκ i l
    cases h : κ i l with
    | none => simp [h] at hl
    | some j => simp only [Option.elim_some, map_zero, Submodule.zero_mem]
  have hM (S : Finset (Fin b)) :
      gaussianJointMoment (windowGaussianKernel C.transpose)
        (windowGaussianKernel_det_ne_zero C.transpose) (fun i => gaussianOccurrenceLift (X i)) S =
      gaussianJointMoment (windowGaussianKernel C'.transpose)
        (windowGaussianKernel_det_ne_zero C'.transpose) (fun i => gaussianOccurrenceLift (X i)) S := by
    rw [gaussianOccurrenceLift_jointMoment, gaussianOccurrenceLift_jointMoment]
    exact externalCovarianceFunctional_eq_of_supported C C' ∅ (by simp)
      (gaussianExternalWordsOn_list_prod ∅ X _ fun i _ => hX i)
  change gaussianCovarianceJointCumulant C X = gaussianCovarianceJointCumulant C' X
  simp only [gaussianCovarianceJointCumulant, gaussianJointCumulant, hM]

private theorem bandCovariance_self (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ) :
    nativeUVC3BandCovariance L hL h h M = 0 := by
  classical
  ext i j
  by_cases hij : i = j <;> simp [nativeUVC3BandCovariance, nativeUVC3BandMultiplier, hij]

/-- Subtracting the empty-shell integrand deletes exactly the placements
in which every fermion slot is retained. The other placements have a
zero empty-shell contribution. -/
theorem nativeUVC3PlacedCumulant_sub_emptyBand
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h k : ℤ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (f i)) (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ)
    (u : Finset (Fin (2*d))) :
    let D (a b : ℤ) := (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL a b M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)))
    letI : Decidable (∀ i j, (κ i j).isSome) := Classical.propDecidable _
    D h k - D k k = if ∀ i j, (κ i j).isSome then 0 else D h k := by
  classical
  intro D
  by_cases hκ : ∀ i j, (κ i j).isSome
  · have hd : D h k = D k k := congrArg ((monomialBasis d).coord u)
      (placedCumulant_eq_of_all_retained L hL M β κ e x _ _ hκ)
    rw [hd, ite_eq_left hκ, sub_self]
  · have hd : D k k = 0 := by
      have he := referenceUV_torusPlacedCumulant_coord_emptyBand L hL M k 0 β κ e heven x u
      simpa only [D, bandCovariance_self, referenceUV_bandCovariance_self, Nat.cast_zero,
        add_zero, neg_zero, hκ, ite_false] using he
    rw [hd, ite_eq_right hκ, sub_zero]

/-- Carry subtraction holds at the signed measure level, before pinning
and taking variation, for the same restored blocks and placement. -/
theorem nativeUVC3PlacedPushforward_sub_emptyBand
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ} {Y : Type*} [MeasurableSpace Y]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h k : ℤ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (f i)) (u : Finset (Fin (2*d)))
    (τ : VectorMeasure (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) ℂ)
    (keep : (∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) → Y) :
    let D (a b : ℤ) x := (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL a b M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)))
    let P a b := (τ.withDensity (D a b) (ContinuousLinearMap.mul ℝ ℂ)).map keep
    letI : Decidable (∀ i j, (κ i j).isSome) := Classical.propDecidable _
    P h k - P k k = if ∀ i j, (κ i j).isSome then 0 else P h k := by
  classical
  intro D P
  by_cases hκ : ∀ i j, (κ i j).isSome
  · rw [ite_eq_left hκ]
    have hd : D h k = D k k := by
      funext x
      apply sub_eq_zero.mp
      simpa only [D, ite_eq_left hκ] using
        (nativeUVC3PlacedCumulant_sub_emptyBand L hL M h k β κ e heven x u)
    have hp : P h k = P k k := congrArg (fun F =>
      (τ.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map keep) hd
    rw [hp, sub_self]
  · rw [ite_eq_right hκ]
    have hd : D k k = 0 := by
      funext x
      apply sub_eq_self.mp
      simpa only [D, ite_eq_right hκ] using
        (nativeUVC3PlacedCumulant_sub_emptyBand L hL M h k β κ e heven x u)
    have hp : P k k = 0 := by simp only [P, hd, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]
    rw [hp, sub_zero]

/-- The lower-band change is the difference of the two contractions
on the same upper coefficient family and common carrier. The second
contraction has the empty shell. Both terms have the same restoring
volume factor, even in the presence of source contacts. -/
theorem nativeUVC3TopCoefficient_sub_eq_pinnedShellIncrement
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (width : ℝ) (hw : 0 < width) (hside : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (j : Fin u.card ⊕ Fin q) (α : Fin u.card → Bool × Bool) :
    let v := nativeUVTorusPotential L width hL hw
    let K h := nativeUVC3TopCoefficient L width hL hw top h M r χ α j
    let C (h : ℤ) := nativeUVC3TopConnectedShellContraction (r := r) L hL top M (M+1) h k v χ u α
    K (k-1) - K k =
      ((L : ℂ)^2)⁻¹ • (referenceUV_wrappedCoefficientReanchor L j (C (k-1 : ℕ)) -
        referenceUV_wrappedCoefficientReanchor L j (C k)) := by
  intro v K C
  obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  have hv : Continuous v := (H L hL hside).continuous
  have hk' : (k : ℤ) ≤ ((M+1 : ℕ) : ℤ) := by
    exact_mod_cast hkM.trans (Nat.le_succ M)
  have hCarry : K k =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j (C k) := by
    unfold C
    rw [← nativeUVC3TopFullCoefficient_eq_shellContraction L hL top M k k hk' hk' v hv χ u j α,
      nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL _ hv χ α, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_smul]
    rfl
  have hStep : K (k-1) =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j (C (k-1 : ℕ)) :=
    nativeUVC3TopCoefficient_eq_pinnedShellContraction L hL width hw hside top M k hk hkM χ u j α
  rw [hStep, hCarry, smul_sub]

/-- An unbalanced placement vanishes pointwise before any variation
estimate. The fast colours count actual shell occurrences, while
surviving generators are fixed by the colour change. The argument
works for any covariance on the finite C.3 probe carrier. -/
theorem nativeUVC3PlacedCumulant_eq_zero_of_unbalanced
    {b d t : ℕ} {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ)
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite ≠
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) :
    gaussianCovarianceJointCumulant C
      (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)) = 0 := by
  let a := jetKernelOneStepInputFamily f
  let σ := jetKernelOneStepInputEnum f
  let role := referenceUV_torusPlacedRole β κ
  let χ j := (β (σ.symm j).1 (σ.symm j).2).1
  let y j := x (σ.symm j).1 (.inl (σ.symm j).2)
  let B := fun j => referenceUV_positionProbe L hL M (χ j) (y j)
  let W := fun j => referenceUV_positionProbe L hL M (χ j) (-y j)
  let E := fun j => (κ (σ.symm j).1 (σ.symm j).2).elim 0 e
  let g := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let V := firstTreeRoleVectors role id id E
  have hw (i : Fin b) :
      ExteriorAlgebra.map g (a.insertion V i) =
        referenceUV_torusPlacedWord L hL M β κ e i (x i) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    simp only [a, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, referenceUV_torusPlacedWord,
      List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext l
    apply congrArg (ExteriorAlgebra.ι ℂ)
    change g (V (σ ⟨i,l⟩)) = _
    have hh : σ.symm (σ ⟨i,l⟩) = ⟨i,l⟩ := σ.symm_apply_apply ⟨i,l⟩
    have hr : role (σ ⟨i,l⟩) = (match κ i l with
      | some _ => FirstTreeFieldRole.external
      | none => if (β i l).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) := by
      change (match κ (σ.symm (σ ⟨i,l⟩)).1 (σ.symm (σ ⟨i,l⟩)).2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β (σ.symm (σ ⟨i,l⟩)).1 (σ.symm (σ ⟨i,l⟩)).2).2 then
            FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
      rw [hh]
    cases hκ : κ i l <;> cases hβ : (β i l).2 <;>
      simp [g, V, firstTreeRoleVectors, hr, B, W, χ, y, E, hh,
        hκ, hβ, referenceUV_positionFieldVector] <;> rw [hh] <;> simp [hκ]
  simp_rw [← hw]
  rw [referenceUV_covarianceCumulant_linear]
  exact firstTreeUnbalancedChoice_cumulant _ a role id id E (Ne.symm hc)

end TiltedIsing.Impl.Reference
