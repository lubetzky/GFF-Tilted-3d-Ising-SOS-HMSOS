-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSiteTranslation
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRootedSymmetry
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetCarry

/-! # Fourier readout and rooted norm of translated Taylor sites -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock
open scoped ENNReal

variable {N : ℕ}

/-- Enumerate the generators with black indices followed by white indices. -/
noncomputable def taylorJetColorIndex (N : ℕ) :
    Fin (taylorJetDim N) ⊕ Fin (taylorJetDim N) ≃ Fin (2 * taylorJetDim N) :=
  finSumFinEquiv.trans (finCongr (by omega))

private theorem taylorJetColorIndex_black (i : Fin (taylorJetDim N)) :
    taylorJetColorIndex N (.inl i) = i.castLE (by omega) := by
  apply Fin.ext
  simp [taylorJetColorIndex]

private theorem taylorJetColorIndex_white (i : Fin (taylorJetDim N)) :
    taylorJetColorIndex N (.inr i) = ⟨taylorJetDim N + i.val, by omega⟩ := by
  apply Fin.ext
  simp [taylorJetColorIndex, Nat.add_comm]

private theorem taylorJetColorIndex_site (i : Fin (taylorJetDim N) ⊕ Fin (taylorJetDim N)) :
    genSite (taylorJetColorIndex N i) = i.elim id id := by
  cases i with
  | inl i =>
    rw [taylorJetColorIndex_black]
    exact Fin.ext (by simp [genSite, i.isLt])
  | inr i =>
    rw [taylorJetColorIndex_white]
    have h : ¬taylorJetDim N + i.val < taylorJetDim N := by omega
    exact Fin.ext (by simp [genSite, h])

/-- The permutation underlying the signed translation on both colors. -/
noncomputable def taylorJetGeneratorShift (a : Fin N × Fin N) :
    Equiv.Perm (Fin (2 * taylorJetDim N)) :=
  ((taylorJetColorIndex N).symm.trans
    ((taylorJetIndexShift a).sumCongr (taylorJetIndexShift a))).trans (taylorJetColorIndex N)

private theorem genSite_taylorJetGeneratorShift (a : Fin N × Fin N)
    (i : Fin (2 * taylorJetDim N)) :
    genSite (taylorJetGeneratorShift a i) = taylorJetIndexShift a (genSite i) := by
  obtain ⟨i, rfl⟩ := (taylorJetColorIndex N).surjective i
  cases i <;> simp [taylorJetGeneratorShift, taylorJetColorIndex_site]

private theorem firstStepGaussianLinearGeneratorMap_taylorJetShift (a : Fin N × Fin N)
    (i : Fin (2 * taylorJetDim N)) :
    firstStepGaussianLinearGeneratorMap (taylorJetShiftRows a) (taylorJetShiftRows a)
        (Pi.single i 1) =
      wrapSign ((taylorJetEquiv N).symm (genSite i)).1.1 a •
        Pi.single (taylorJetGeneratorShift a i) 1 := by
  obtain ⟨i, rfl⟩ := (taylorJetColorIndex N).surjective i
  cases i with
  | inl i =>
    have he : taylorJetGeneratorShift a (taylorJetColorIndex N (.inl i)) =
        taylorJetColorIndex N (.inl (taylorJetIndexShift a i)) := by
      simp [taylorJetGeneratorShift]
    rw [he, taylorJetColorIndex_site, taylorJetColorIndex_black, taylorJetColorIndex_black]
    change (firstStepGaussianLinearGeneratorMap (taylorJetShiftRows a) (taylorJetShiftRows a))
      (blackVector i) = (wrapSign ((taylorJetEquiv N).symm i).1.1 a) •
        blackVector (taylorJetIndexShift a i)
    simp [taylorJetShiftRows, ite_smul]
  | inr i =>
    have he : taylorJetGeneratorShift a (taylorJetColorIndex N (.inr i)) =
        taylorJetColorIndex N (.inr (taylorJetIndexShift a i)) := by
      simp [taylorJetGeneratorShift]
    rw [he, taylorJetColorIndex_site, taylorJetColorIndex_white, taylorJetColorIndex_white]
    change (firstStepGaussianLinearGeneratorMap (taylorJetShiftRows a) (taylorJetShiftRows a))
      (whiteVector i) = (wrapSign ((taylorJetEquiv N).symm i).1.1 a) •
        whiteVector (taylorJetIndexShift a i)
    simp [taylorJetShiftRows, ite_smul]

private theorem taylorJetTranslate_generator (a : Fin N × Fin N)
    (plus : Bool) (s : TaylorJetSite N) :
    taylorJetTranslate a (taylorJetGenerator N plus s) =
      wrapSign s.1.1 a • taylorJetGenerator N plus (taylorJetShift a s) := by
  unfold taylorJetTranslate taylorJetGenerator
  cases plus <;> simp only [Bool.false_eq_true, ite_true, ite_false, ExteriorAlgebra.map_apply_ι,
    firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white] <;>
    simp [taylorJetShiftRows, taylorJetIndexShift, ite_smul]

/-- Applying the signed grid translation before reading a jet polynomial
is the same as translating its external momentum-space polynomial. -/
theorem taylorJetReadout_translate (c0 L : ℝ) (hN : 0 < N) (a : Fin N × Fin N)
    (Y : Algebra (taylorJetDim N)) :
    taylorJetReadout c0 L N (taylorJetTranslate a Y) =
      taylorModeTranslate c0 L N a (taylorJetReadout c0 L N Y) := by
  have h : (taylorJetReadout c0 L N).comp (taylorJetTranslate a) =
      (taylorModeTranslate c0 L N a).comp (taylorJetReadout c0 L N) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ (Fin (2 * taylorJetDim N))).ext fun i => ?_
    let s := (taylorJetEquiv N).symm (genSite i)
    let plus := !(genBlack i)
    have hi : ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ (Fin (2 * taylorJetDim N))) i) =
        taylorJetGenerator N plus s := by
      rw [Pi.basisFun_apply, taylorJetGenerator, Equiv.apply_symm_apply]
      congr 1
      have he := fastVector_eq i
      cases hb : genBlack i <;> simpa only [plus, hb, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] using he.symm
    change taylorJetReadout c0 L N (taylorJetTranslate a (ExteriorAlgebra.ι ℂ _)) =
      taylorModeTranslate c0 L N a (taylorJetReadout c0 L N (ExteriorAlgebra.ι ℂ _))
    rw [hi, taylorJetTranslate_generator, map_smul, taylorJetReadout_generator,
      taylorJetReadout_generator]
    change wrapSign s.1.1 a • modeWeightedPositionField c0 L N plus s.1.2 _
      (s.1.1 + a) = _
    rw [modeWeightedPositionField_samplePoint_shift c0 L hN a s.1.1, smul_smul,
      wrapSign_mul_self, one_smul]
    rfl
  exact AlgHom.congr_fun h Y

/-- Uniform translation average on the Taylor-site algebra. -/
noncomputable def taylorJetGridAverage (N : ℕ) :
    Algebra (taylorJetDim N) →ₗ[ℂ] Algebra (taylorJetDim N) :=
  ((N : ℂ)^2)⁻¹ • ∑ a : Fin N × Fin N, (taylorJetTranslate a).toLinearMap

/-- Averaging the signed jet polynomial has the same Fourier readout
as averaging its external translates. -/
theorem taylorJetReadout_gridAverage (c0 L : ℝ) (hN : 0 < N)
    (Y : Algebra (taylorJetDim N)) :
    taylorJetReadout c0 L N (taylorJetGridAverage N Y) =
      taylorGridAverage c0 L N (taylorJetReadout c0 L N Y) := by
  simp only [taylorJetGridAverage, taylorGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, map_smul, map_sum, taylorJetReadout_translate c0 L hN]

/-- Averaging fixes a translation-invariant site polynomial. -/
theorem taylorJetGridAverage_eq_of_invariant (hN : 0 < N)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ a : Fin N × Fin N, taylorJetTranslate a Y = Y) :
    taylorJetGridAverage N Y = Y := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    hY, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    ← pow_two, smul_smul]
  rw [Nat.cast_pow, inv_mul_cancel₀ (pow_ne_zero 2 hN'), one_smul]

private theorem scaleTorusPoint_add_grid (L : ℝ) (hN : 0 < N) (k : ℕ)
    (j a : Fin N × Fin N) :
    scaleTorusPoint L N k (j+a) = scaleTorusPoint L N k j + scaleTorusPoint L N k a := by
  have hp (u v : ℝ) (w : ℤ) :
      (↑((u+v-L*(w : ℝ)) / (2 : ℝ)^k) : AddCircle (L / (2 : ℝ)^k)) =
        (↑(u / (2 : ℝ)^k)) + (↑(v / (2 : ℝ)^k)) := by
    rw [sub_div, add_div, mul_comm L, mul_div_assoc, ← zsmul_eq_mul,
      AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  unfold scaleTorusPoint
  rw [samplePoint_add hN]
  exact Prod.ext (hp ..) (hp ..)

/-- The rooted physical activity is unchanged by the twisted grid
shift, including its spatial, valence and derivative weights. -/
theorem taylorJetDiameterPhysicalActivity_translate (L : ℝ) (hN : 0 < N)
    (k : ℕ) (κ ρ : ℝ) (a : Fin N × Fin N) (Y : Algebra (taylorJetDim N))
    (g : Fin (2 * taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetTranslate a Y)
        (taylorJetGeneratorShift a g) =
      taylorJetDiameterPhysicalActivity L N k κ ρ Y g := by
  unfold taylorJetDiameterPhysicalActivity taylorJetTranslate
  apply rootedJetActivity_map_signedPerm _ _ (fun i => wrapSign
    ((taylorJetEquiv N).symm (genSite i)).1.1 a)
  · intro i
    have h := congrArg norm (wrapSign_mul_self ((taylorJetEquiv N).symm (genSite i)).1.1 a)
    rw [norm_mul, norm_one] at h
    nlinarith [norm_nonneg (wrapSign ((taylorJetEquiv N).symm (genSite i)).1.1 a)]
  · exact firstStepGaussianLinearGeneratorMap_taylorJetShift a
  · intro i
    rw [genSite_taylorJetGeneratorShift]
    simp only [taylorJetIndexShift, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  · intro S
    have hpos (i : Fin (2 * taylorJetDim N)) :
        taylorJetPosition L N k (taylorJetGeneratorShift a i) =
          taylorJetPosition L N k i + scaleTorusPoint L N k a := by
      simp only [taylorJetPosition, genSite_taylorJetGeneratorShift, taylorJetIndexShift,
        Equiv.trans_apply, Equiv.symm_apply_apply]
      exact scaleTorusPoint_add_grid L hN k _ a
    have hi : Isometry (fun x => x + scaleTorusPoint L N k a) :=
      Isometry.of_dist_eq fun x y => dist_add_right x y _
    simp only [Finset.card_map, taylorJetDiameterWeight, Finset.coe_image, Finset.coe_map,
      Set.image_image, Equiv.toEmbedding_apply, hpos]
    have hs :
        (fun i => taylorJetPosition L N k i + scaleTorusPoint L N k a) '' (↑S : Set _) =
          (fun x => x + scaleTorusPoint L N k a) '' (taylorJetPosition L N k '' ↑S) :=
      (Set.image_image (fun x => x + scaleTorusPoint L N k a)
        (taylorJetPosition L N k) (↑S : Set _)).symm
    rw [hs, hi.diam_image]

end TiltedIsing.Impl.Reference.GMT20Parameters
