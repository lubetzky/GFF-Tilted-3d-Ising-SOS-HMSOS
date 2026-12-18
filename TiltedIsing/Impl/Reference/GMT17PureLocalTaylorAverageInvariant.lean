-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm
public import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling
public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import Mathlib.Tactic

/-! # Translation invariance of the averaged even remainder

Antiperiodic translations compose up to a common sign on generators.
The sign disappears in every even exterior degree, making the grid
average translation invariant on the polynomials used in the restart.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster

variable {N : ℕ}

private theorem wrapNum_add_assoc (hN : 0 < N) (j a b : Fin N) :
    wrapNum j a + wrapNum (j + a) b = wrapNum a b + wrapNum j (a + b) := by
  letI : NeZero N := ⟨hN.ne'⟩
  have he := congrArg (fun i : Fin N => (i.val : ℤ)) (add_assoc j a b)
  rw [val_add_eq (j+a) b, val_add_eq j (a+b), val_add_eq j a, val_add_eq a b] at he
  apply mul_left_cancel₀ (show (N : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr hN.ne')
  linarith only [he]

private theorem wrapSign_add_assoc (hN : 0 < N) (j a b : Fin N × Fin N) :
    wrapSign j a * wrapSign (j+a) b = wrapSign a b * wrapSign j (a+b) := by
  simp only [wrapSign, Prod.fst_add, Prod.snd_add, ← zsgn_add]
  apply congrArg zsgn
  linarith only [wrapNum_add_assoc hN j.1 a.1 b.1, wrapNum_add_assoc hN j.2 a.2 b.2]

private theorem taylorJetTranslate_apply_generator (a : Fin N × Fin N)
    (p : Bool) (s : TaylorJetSite N) :
    taylorJetTranslate a (taylorJetGenerator N p s) =
      wrapSign s.1.1 a • taylorJetGenerator N p (taylorJetShift a s) := by
  unfold taylorJetTranslate taylorJetGenerator
  cases p <;> simp only [Bool.false_eq_true, ite_true, ite_false, ExteriorAlgebra.map_apply_ι,
    firstStepGaussianLinearGeneratorMap_black, firstStepGaussianLinearGeneratorMap_white] <;>
    simp [taylorJetShiftRows, taylorJetIndexShift, ite_smul]

private theorem siteScaleBy_const_even {d : ℕ} (s : ℂ) (hs : s*s = 1)
    (Y : Algebra d) (he : ∀ S, (monomialBasis d).coord S Y ≠ 0 → Even S.card) :
    siteScaleBy (fun _ => s) Y = Y := by
  apply (monomialBasis d).ext_elem
  intro S
  change (monomialBasis d).coord S (siteScaleBy (fun _ => s) Y) = (monomialBasis d).coord S Y
  rw [coord_siteScaleBy]
  by_cases hS : (monomialBasis d).coord S Y = 0
  · simp [hS]
  · obtain ⟨m, hm⟩ := he S hS
    rw [Finset.prod_const, hm, ← two_mul, pow_mul, pow_two, hs, one_pow, one_mul]

/-- On an even polynomial, twisted translations compose by grid
addition. This accounts for the common wrap sign on every field. -/
theorem taylorJetTranslate_add_of_even (hN : 0 < N)
    (a b : Fin N × Fin N) (Y : Algebra (taylorJetDim N))
    (he : ∀ S, (monomialBasis (taylorJetDim N)).coord S Y ≠ 0 → Even S.card) :
    taylorJetTranslate b (taylorJetTranslate a Y) = taylorJetTranslate (a+b) Y := by
  letI : NeZero N := ⟨hN.ne'⟩
  let f : Fin (2*taylorJetDim N) → ℂ := fun _ => wrapSign a b
  have h :
      (taylorJetTranslate b).comp (taylorJetTranslate a) =
        (taylorJetTranslate (a+b)).comp (siteScaleBy f) := by
    apply ExteriorAlgebra.hom_ext
    refine (Pi.basisFun ℂ (Fin (2*taylorJetDim N))).ext fun i => ?_
    let s := (taylorJetEquiv N).symm (genSite i)
    let p := !(genBlack i)
    have hi : ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ (Fin (2*taylorJetDim N))) i) =
        taylorJetGenerator N p s := by
      rw [Pi.basisFun_apply, taylorJetGenerator, Equiv.apply_symm_apply]
      congr 1
      have h := fastVector_eq i
      cases hb : genBlack i <;> simpa only [p, hb, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] using h.symm
    change taylorJetTranslate b (taylorJetTranslate a (ExteriorAlgebra.ι ℂ _)) =
      taylorJetTranslate (a+b) (siteScaleBy f (ExteriorAlgebra.ι ℂ _))
    have hf :
        siteScaleBy f (ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ (Fin (2*taylorJetDim N))) i)) =
          wrapSign a b • taylorJetGenerator N p s := by
      rw [siteScaleBy, ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis, map_smul, hi]
    rw [hf, hi, taylorJetTranslate_apply_generator, map_smul, map_smul,
      taylorJetTranslate_apply_generator, taylorJetTranslate_apply_generator, smul_smul, smul_smul]
    have hshift : taylorJetShift b (taylorJetShift a s) = taylorJetShift (a+b) s := by
      change (((s.1.1 + a + b, s.1.2), s.2) : TaylorJetSite N) =
        ((s.1.1 + (a+b), s.1.2), s.2)
      rw [add_assoc]
    rw [hshift]
    congr 1
    exact wrapSign_add_assoc hN s.1.1 a b
  have hh := AlgHom.congr_fun h Y
  simpa only [AlgHom.comp_apply, f, siteScaleBy_const_even _ (wrapSign_mul_self a b) Y he] using hh

/-- The average of any even jet polynomial is fixed by the twisted
grid translation, regardless of where its original words were anchored. -/
theorem taylorJetTranslate_gridAverage_of_even (hN : 0 < N)
    (b : Fin N × Fin N) (Y : Algebra (taylorJetDim N))
    (he : ∀ S, (monomialBasis (taylorJetDim N)).coord S Y ≠ 0 → Even S.card) :
    taylorJetTranslate b (taylorJetGridAverage N Y) = taylorJetGridAverage N Y := by
  letI : NeZero N := ⟨hN.ne'⟩
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    map_smul, map_sum, taylorJetTranslate_add_of_even hN _ b Y he]
  apply congrArg (((((N : ℂ)^2)⁻¹) • ·) : Algebra (taylorJetDim N) → Algebra (taylorJetDim N))
  exact Fintype.sum_equiv (Equiv.addRight b) _ _ (fun a => rfl)

private theorem siteRescaleEven_of_homogeneous {d k : ℕ} (c : ℂ) (Y : Algebra d)
    (hY : Y ∈ ⋀[ℂ]^k (GeneratorSpace d)) :
    siteRescaleEven c Y = c ^ (k / 2) • Y := by
  have hz (S : Finset (Fin (2*d))) (hS : k ≠ S.card) : (monomialBasis d).repr Y S = 0 := by
    simp only [monomialBasis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
    apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
    · simpa using hS
    · exact hY
  rw [← (monomialBasis d).sum_repr Y]
  simp only [map_sum, map_smul, Finset.smul_sum, siteRescaleEven, Module.Basis.constr_basis]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : k = S.card
  · rw [hS, smul_comm]
  · rw [hz S hS, zero_smul, zero_smul, smul_zero]

/-- Exterior maps on generators preserve the field normalization on
each degree. -/
theorem siteRescaleEven_map (c : ℂ) {d d' : ℕ}
    (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d') (Y : Algebra d) :
    siteRescaleEven c (ExteriorAlgebra.map F Y) = ExteriorAlgebra.map F (siteRescaleEven c Y) := by
  have hdeg (S : Finset (Fin (2*d))) :
      ExteriorAlgebra.map F (monomialBasis d S) ∈ ⋀[ℂ]^S.card (GeneratorSpace d') := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [SiteCluster.monomialBasis_eq_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
    exact Set.mem_range_self _
  rw [← (monomialBasis d).sum_repr Y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [siteRescaleEven_of_homogeneous c _ (hdeg S)]
  simp only [siteRescaleEven, Module.Basis.constr_basis, map_smul]

/-- One may field-normalize before or after averaging the signed Taylor
remainder, with the same representative in the next integration. -/
theorem siteRescaleEven_taylorJetGridAverage (c : ℂ) (Y : Algebra (taylorJetDim N)) :
    siteRescaleEven c (taylorJetGridAverage N Y) = taylorJetGridAverage N (siteRescaleEven c Y) := by
  simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, taylorJetTranslate, map_smul, map_sum, siteRescaleEven_map]

end TiltedIsing.Impl.Reference.GMT20Parameters
