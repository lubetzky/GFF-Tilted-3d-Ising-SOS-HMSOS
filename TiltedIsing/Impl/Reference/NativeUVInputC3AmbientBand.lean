-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3Carrier
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementAmbient
import Mathlib.Tactic

/-! # Enlarging the finite Fourier carrier of a fixed C.3 band -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The spatial covariance of a fixed band with a separately chosen
finite Fourier carrier for its probes. -/
noncomputable def nativeUVC3SpatialBandOn (L : ℝ) (hL : 0 < L) (h k : ℤ)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ n : ReferenceDensityRetainedMode L hL M,
    nativeUVC3BandMultiplier L h k ω n.1 *
      Complex.exp (referenceDensityTorusRawFourierPhase L n.1 x)

/-- At the band's own upper index this is the original signed
Fourier sum of the pinned coefficient. -/
theorem nativeUVC3SpatialBandOn_eq_spatialBand
    (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3SpatialBandOn L hL h M M ω x = nativeUVC3SpatialBand L hL h M ω x := rfl

/-- Every newly available label has zero covariance for the fixed
band. The probe carrier can therefore be enlarged without changing
the spatial kernel. -/
theorem nativeUVC3SpatialBandOn_eq_of_ambient_le
    (L : ℝ) (hL : 0 < L) (h k : ℤ) (M M' : ℕ)
    (hh : h ≤ M) (hk : k ≤ M) (hMM' : M ≤ M') (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3SpatialBandOn L hL h k M ω x =
      nativeUVC3SpatialBandOn L hL h k M' ω x := by
  classical
  let T := ReferenceDensityRetainedMode L hL M
  let T' := ReferenceDensityRetainedMode L hL M'
  have hsub : referenceDensityRetainedModeSet L M ⊆ referenceDensityRetainedModeSet L M' := by
    intro n hn
    rw [nativeUVC3_mem_retainedModeSet_iff] at hn ⊢
    exact hn.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hMM') (by norm_num))
  let e : T ↪ T' := ⟨fun n => ⟨n.val, hsub n.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun n : T' => n.val) he)⟩
  let f (n : ℤ × ℤ) :=
    nativeUVC3BandMultiplier L h k ω n *
      Complex.exp (referenceDensityTorusRawFourierPhase L n x)
  change ((L : ℂ)^2)⁻¹ * (∑ n : T, f n.val) =
    ((L : ℂ)^2)⁻¹ * (∑ n : T', f n.val)
  congr 1
  calc
    _ = ∑ n ∈ (Finset.univ : Finset T).map e, f n.val := (Finset.sum_map _ _ _).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro n _ hn
      have hn' : n.val ∉ referenceDensityRetainedModeSet L M := by
        intro hmem
        exact hn (Finset.mem_map.mpr ⟨⟨n.val, hmem⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      simp only [f, nativeUVC3BandMultiplier,
        nativeUVC3ScaleCutoff_zero_of_notMem_retainedModeSet L M h hh _ hn',
        nativeUVC3ScaleCutoff_zero_of_notMem_retainedModeSet L M k hk _ hn',
        sub_self, Complex.ofReal_zero, zero_div, zero_mul]

/-- The fixed-band covariance on labelled black and white occurrences
with an independent Fourier carrier. -/
noncomputable def nativeUVC3OccurrenceCovarianceOn {q : ℕ}
    (L : ℝ) (hL : 0 < L) (h k : ℤ) (M : ℕ)
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    if χ i = χ' j then -nativeUVC3SpatialBandOn L hL h k M (χ i) (x i - y j) else 0

/-- A same-chirality Gaussian contraction of two position probes is
exactly the spatial band, with the displacement of the two lifts. -/
theorem nativeUVC3PositionProbe_contract_on (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h upper : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceUV_positionProbe L hL M ω x i *
      nativeUVC3BandCovariance L hL h upper M i j *
        referenceUV_positionProbe L hL M ω (-y) j) =
      nativeUVC3SpatialBandOn L hL h upper M ω (x-y) := by
  classical
  let K := nativeUVC3BandCovariance L hL h upper M
  let b := referenceUV_positionProbe L hL M ω x
  let w := referenceUV_positionProbe L hL M ω (-y)
  have hdiag (i) : (∑ j, b i * K i j * w j) = b i * K i i * w i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [K, nativeUVC3BandCovariance, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  simp_rw [show referenceUV_positionProbe L hL M ω x = b from rfl,
    show referenceUV_positionProbe L hL M ω (-y) = w from rfl]
  change (∑ i, ∑ j, b i * K i j * w j) = _
  simp_rw [hdiag]
  rw [← Equiv.sum_comp (referenceDensityTorusFieldModeEquiv L hL M)
    (fun i => b i * K i i * w i), Fintype.sum_prod_type]
  have hp (k : ReferenceDensityRetainedMode L hL M) :
    referenceDensityTorusRawFourierPhase L k.1 x +
        referenceDensityTorusRawFourierPhase L k.1 (-y) =
      referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have hentry (χ : Bool) (k : ReferenceDensityRetainedMode L hL M) :
      let i := referenceDensityTorusFieldModeEquiv L hL M (χ, k)
      b i * K i i * w i =
        if χ = ω then ((L : ℂ)^4)⁻¹ *
          (Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (x-y)) * K i i)
        else 0 := by
    dsimp [b,w,referenceUV_positionProbe,referenceDensityTorusDecode]
    simp only [Equiv.symm_apply_apply]
    split_ifs with hc
    · rw [← hp, Complex.exp_add, show ((L : ℂ)^4)⁻¹ = (((L : ℂ)^2)⁻¹)^2 by
        field_simp [Complex.ofReal_ne_zero.mpr hL.ne']]
      ring
    · simp
  have hvol (z d : ℂ) :
      ((L : ℂ)^4)⁻¹ * (z * ((L : ℂ)^2 * d)) = ((L : ℂ)^2)⁻¹ * (d*z) := by
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne'] <;> ring
  simp_rw [hentry, Fintype.sum_bool]
  cases ω <;>
    simp [K, nativeUVC3BandCovariance, referenceDensityTorusDecode, hvol,
      nativeUVC3SpatialBandOn, Finset.mul_sum]

/-- Pulling the common-carrier Fourier covariance back along independent
black and white position probes gives the signed spatial covariance. -/
theorem nativeUVC3OccurrenceCovarianceOn_eq_pullback
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h upper : ℤ) {q : ℕ}
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    nativeUVC3OccurrenceCovarianceOn L hL h upper M χ χ' x y =
      Matrix.of (fun i j => ∑ a, ∑ b,
        referenceUV_positionProbe L hL M (χ i) (x i) a *
          (-nativeUVC3BandCovariance L hL h upper M) a b *
          referenceUV_positionProbe L hL M (χ' j) (-y j) b) := by
  classical
  ext i j
  simp only [nativeUVC3OccurrenceCovarianceOn, Matrix.of_apply]
  split_ifs with heq
  · rw [← heq]
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (nativeUVC3PositionProbe_contract_on L hL M h upper (χ i) (x i) (y j))).symm
  · symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst b
      by_cases ha : (referenceDensityTorusDecode L hL M a).1 = χ i
      · have hb : (referenceDensityTorusDecode L hL M a).1 ≠ χ' j := ha ▸ heq
        simp [referenceUV_positionProbe, hb]
      · simp [referenceUV_positionProbe, ha]
    · simp [nativeUVC3BandCovariance, Matrix.diagonal_apply_ne _ hab]

/-- Change the finite probe carrier in a placed cumulant by pulling
its Gaussian covariance back to the finite set of field occurrences.
The retained generators and all position coordinates are the same. -/
theorem nativeUVC3PlacedCumulant_eq_of_ambient_le
    {b d t : ℕ} {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M M' : ℕ) (h k : ℤ)
    (hh : h ≤ M) (hk : k ≤ M) (hMM' : M ≤ M')
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) :
    gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL h k M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i)) =
      gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL h k M')
        (fun i => referenceUV_torusPlacedWord L hL M' β κ e i (x i)) := by
  classical
  let m := Fintype.card (Σ i : Fin b, Fin (f i))
  let a : (Σ i : Fin b, Fin (f i)) ≃ Fin m := Fintype.equivFin _
  let χ (j : Fin m) := (β (a.symm j).1 (a.symm j).2).1
  let y (j : Fin m) := x (a.symm j).1 (.inl (a.symm j).2)
  have hχ (i : Fin b) (l : Fin (f i)) : χ (a ⟨i,l⟩) = (β i l).1 := by
    dsimp only [χ]
    rw [a.symm_apply_apply]
  have hy (i : Fin b) (l : Fin (f i)) : y (a ⟨i,l⟩) = x i (.inl l) := by
    dsimp only [y]
    rw [a.symm_apply_apply]
  let X (i : Fin b) : GaussianExternalAlgebra m d :=
    ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
      (κ i l).elim ((if (β i l).2 then blackVector (a ⟨i,l⟩) else whiteVector (a ⟨i,l⟩)), 0)
        (fun j => (0, e j)))
  have hp (P : ℕ) :
      gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL h k P)
          (fun i => referenceUV_torusPlacedWord L hL P β κ e i (x i)) =
        gaussianCovarianceJointCumulant
          (nativeUVC3OccurrenceCovarianceOn L hL h k P χ χ y y) X := by
    let B := fun j => referenceUV_positionProbe L hL P (χ j) (y j)
    let W := fun j => referenceUV_positionProbe L hL P (χ j) (-y j)
    let g := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    have hw (i : Fin b) :
        ExteriorAlgebra.map g (X i) = referenceUV_torusPlacedWord L hL P β κ e i (x i) := by
      dsimp only [X, referenceUV_torusPlacedWord]
      rw [ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext l
      cases hκ : κ i l with
      | none =>
        cases hc : (β i l).2 <;>
          simp [g, B, W, hχ, hy, hκ, hc, referenceUV_positionFieldVector, Function.comp_def]
      | some j =>
        simp [g, hκ, Function.comp_def]
    simp_rw [← hw]
    rw [referenceUV_covarianceCumulant_linear]
    rw [nativeUVC3OccurrenceCovarianceOn_eq_pullback L hL P h k χ χ y y]
  rw [hp M, hp M']
  congr 1
  ext i j
  simp only [nativeUVC3OccurrenceCovarianceOn, Matrix.of_apply,
    nativeUVC3SpatialBandOn_eq_of_ambient_le L hL h k M M' hh hk hMM']

end TiltedIsing.Impl.Reference
