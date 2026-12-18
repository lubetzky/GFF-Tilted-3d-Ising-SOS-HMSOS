-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFourierBand
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra
import TiltedIsing.Impl.Reference.NativeUVInputC3AmbientBand
import Mathlib.Tactic

/-! # The transported cutoff on an enlarged Fourier probe carrier -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual upper cutoff, with an independent carrier for the field
probes used in Fourier uniqueness. -/
noncomputable def nativeUVC3TopBandCovarianceOn (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M A : ℕ) :
    Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL A)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL A))) ℂ :=
  Matrix.diagonal fun i =>
    let n := referenceDensityTorusDecode L hL A i
    (L : ℂ)^2 * nativeUVC3TopBandMultiplier L t h M n.1 n.2.1

/-- The spatial pullback with both the physical cutoff index and the
Fourier carrier size recorded. -/
noncomputable def nativeUVC3TopSpatialBandOn (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M A : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ)^2)⁻¹ * ∑ n : ReferenceDensityRetainedMode L hL A,
    nativeUVC3TopBandMultiplier L t h M ω n.val *
      Complex.exp (referenceDensityTorusRawFourierPhase L n.val x)

/-- Enlarging the Fourier test carrier leaves the actual transported
upper band unchanged on positions. All added entries vanish by support. -/
theorem nativeUVC3TopSpatialBandOn_eq_of_ambient_le (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h : ℤ) (M A : ℕ) (hh : h ≤ (M+1 : ℕ))
    (hA : M+1 ≤ A) (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBandOn L hL t h M A ω x = nativeUVC3TopSpatialBand L hL t h M ω x := by
  classical
  let T := ReferenceDensityRetainedMode L hL (M+1)
  let U := ReferenceDensityRetainedMode L hL A
  have hsub : referenceDensityRetainedModeSet L (M+1) ⊆ referenceDensityRetainedModeSet L A := by
    intro n hn
    rw [nativeUVC3_mem_retainedModeSet_iff] at hn ⊢
    exact hn.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hA) (by norm_num))
  let e : T ↪ U := ⟨fun n => ⟨n.val,hsub n.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun n : U => n.val) he)⟩
  let f (n : ℤ × ℤ) := nativeUVC3TopBandMultiplier L t h M ω n *
    Complex.exp (referenceDensityTorusRawFourierPhase L n x)
  change ((L : ℂ)^2)⁻¹ * (∑ n : U, f n.val) =
    ((L : ℂ)^2)⁻¹ * (∑ n : T, f n.val)
  congr 1
  symm
  have hmap : (∑ n : T, f n.val) =
      ∑ n ∈ (Finset.univ : Finset T).map e, f n.val :=
    (Finset.sum_map (s := (Finset.univ : Finset T)) e (fun n : U => f n.val)).symm
  rw [hmap]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro n _ hn
  have hn' : n.val ∉ referenceDensityRetainedModeSet L (M+1) := by
    intro hmem
    exact hn (Finset.mem_map.mpr ⟨⟨n.val,hmem⟩,Finset.mem_univ _,Subtype.ext rfl⟩)
  have hRad : 4 * (2 : ℝ)^M ≤ momentumNorm (referenceDensityShellMomentum L n.val) := by
    rw [nativeUVC3_mem_retainedModeSet_iff, not_lt] at hn'
    have hscale : (2 : ℝ)*2^(M+1) = 4*2^M := by rw [pow_succ]; ring
    simpa only [hscale] using hn'
  simp only [f, nativeUVC3TopBandMultiplier, nativeUVC3TopCutoff_eq_zero L t M _ hRad,
    nativeUVC3ScaleCutoff_zero_of_notMem_retainedModeSet L (M+1) h hh _ hn',
    sub_self, Complex.ofReal_zero, zero_div, zero_mul]

/-- The finite Gaussian composition still uses the same two bands on an
enlarged probe carrier. -/
theorem nativeUVC3TopBandCovarianceOn_add (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (h k : ℤ) (M A : ℕ) :
    nativeUVC3BandCovariance L hL h k A + nativeUVC3TopBandCovarianceOn L hL t k M A =
      nativeUVC3TopBandCovarianceOn L hL t h M A := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, nativeUVC3BandCovariance, nativeUVC3TopBandCovarianceOn,
      Matrix.diagonal_apply_eq, ← mul_add, nativeUVC3BandMultiplier, nativeUVC3TopBandMultiplier,
      ← add_div]
    push_cast
    congr 2
    ring
  · simp [nativeUVC3BandCovariance, nativeUVC3TopBandCovarianceOn, hij]

/-- A same-chirality Gaussian contraction of two position probes is
exactly the spatial band, with the displacement of the two lifts. -/
theorem nativeUVC3TopPositionProbe_contract_on (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (M A : ℕ) (h : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceUV_positionProbe L hL A ω x i *
      nativeUVC3TopBandCovarianceOn L hL t h M A i j *
        referenceUV_positionProbe L hL A ω (-y) j) =
      nativeUVC3TopSpatialBandOn L hL t h M A ω (x-y) := by
  classical
  let K := nativeUVC3TopBandCovarianceOn L hL t h M A
  let b := referenceUV_positionProbe L hL A ω x
  let w := referenceUV_positionProbe L hL A ω (-y)
  have hdiag (i) : (∑ j, b i * K i j * w j) = b i * K i i * w i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [K, nativeUVC3TopBandCovarianceOn, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  simp_rw [show referenceUV_positionProbe L hL A ω x = b from rfl,
    show referenceUV_positionProbe L hL A ω (-y) = w from rfl]
  change (∑ i, ∑ j, b i * K i j * w j) = _
  simp_rw [hdiag]
  rw [← Equiv.sum_comp (referenceDensityTorusFieldModeEquiv L hL A)
    (fun i => b i * K i i * w i), Fintype.sum_prod_type]
  have hp (k : ReferenceDensityRetainedMode L hL A) :
    referenceDensityTorusRawFourierPhase L k.1 x +
        referenceDensityTorusRawFourierPhase L k.1 (-y) =
      referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have hentry (χ : Bool) (k : ReferenceDensityRetainedMode L hL A) :
      let i := referenceDensityTorusFieldModeEquiv L hL A (χ, k)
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
    simp [K, nativeUVC3TopBandCovarianceOn, referenceDensityTorusDecode, hvol,
      nativeUVC3TopSpatialBandOn, Finset.mul_sum]

/-- The same finite formal shell identity for every real translation of the
upper cutoff, on its own common carrier. This keeps all labelled sources and
the scalar vacuum in the normalization. -/
theorem nativeUVC3TopFormalLogOn_shellStep {V : Type*} [Fintype V] {d : ℕ}
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (h k : ℤ) (M A : ℕ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL A)) →ₗ[ℂ]
      GeneratorSpace d)
    (X : V → Algebra.even (Fintype.card (ReferenceDensityTorusFieldMode L hL A))) :
    let C := -nativeUVC3BandCovariance L hL h k A
    let D i := -nativeUVC3TopBandCovarianceOn L hL t i M A
    referenceUV_formalSourceShellStep (nativeUVIntegration C P).toAddMonoidHom
      (referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (D k) LinearMap.id) X)) =
      referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (D h) P) X) := by
  intro C D
  let G := nativeUVIntegration (D k) LinearMap.id
  let E := nativeUVIntegration C P
  let Z := referenceUV_exponentialPartition G X
  have hZ : Z.constantCoeff = 1 := nativeUVExponentialPartition_constantCoeff _ _ X
  have hC : D k + C = D h := by
    dsimp only [C, D]
    rw [← neg_add]
    exact congrArg Neg.neg ((add_comm _ _).trans (nativeUVC3TopBandCovarianceOn_add L hL t h k M A))
  have hE : E.comp G = nativeUVIntegration (D h) P := by
    rw [nativeUVIntegration_comp, hC]
  have hmap : referenceUV_multivariateSeriesMap E.toAddMonoidHom Z =
      referenceUV_exponentialPartition (E.comp G) X := by
    apply MvPowerSeries.ext
    intro a
    rfl
  change referenceUV_formalSourceShellStep E.toAddMonoidHom (referenceUV_formalSourceLog Z) = _
  rw [referenceUV_formalSourceShellStep, referenceUV_formalSourceExp_formalSourceLog hZ,
    hmap, hE]

end TiltedIsing.Impl.Reference
