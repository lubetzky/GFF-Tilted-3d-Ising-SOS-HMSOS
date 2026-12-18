-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import Mathlib.Tactic

/-!
# Derivative-dependent scaling of the site logarithm

Each jet generator carries its own momentum power. The normalized
covariance is obtained by multiplying both ends by their jet weights.
The same weights are carried to the retained legs of the connected
coefficients. This is the scale change required by the inductive norm
the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open scoped ENNReal

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d : ℕ}

/-- Diagonal scaling of the finite site generators. -/
noncomputable def siteScaleBy (f : Fin (2 * d) → ℂ) : Algebra d →ₐ[ℂ] Algebra d :=
  ExteriorAlgebra.map ((Pi.basisFun ℂ (Fin (2 * d))).constr ℂ fun i =>
    f i • Pi.basisFun ℂ (Fin (2 * d)) i)

private theorem siteScaleBy_monomial (f : Fin (2 * d) → ℂ) (T : Finset (Fin (2 * d))) :
    siteScaleBy f (monomialBasis d T) = (∏ i ∈ T, f i) • monomialBasis d T := by
  classical
  rw [monomialBasis_eq_ιMulti, siteScaleBy, ExteriorAlgebra.map_apply_ιMulti]
  have h : (((Pi.basisFun ℂ (Fin (2 * d))).constr ℂ fun i => f i •
      Pi.basisFun ℂ (Fin (2 * d)) i) ∘
      fun k => (Pi.single (T.orderEmbOfFin rfl k) 1 : GeneratorSpace d)) =
      fun k => f (T.orderEmbOfFin rfl k) • (Pi.single (T.orderEmbOfFin rfl k) 1 :
        GeneratorSpace d) := by
    funext k
    simp only [Function.comp_apply, ← Pi.basisFun_apply, Module.Basis.constr_basis]
  rw [h, AlternatingMap.map_smul_univ]
  congr 1
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ T rfl, Finset.prod_map]
  rfl

/-- The absolute coefficient in the dimensionless norm can be computed
by multiplying the separate generator scales before taking the norm. -/
theorem coord_siteScaleBy (f : Fin (2 * d) → ℂ) (S : Finset (Fin (2 * d))) (Y : Algebra d) :
    (monomialBasis d).coord S (siteScaleBy f Y) =
      (∏ i ∈ S, f i) * (monomialBasis d).coord S Y := by
  classical
  have h : ((monomialBasis d).coord S).comp (siteScaleBy f).toLinearMap =
      (∏ i ∈ S, f i) • (monomialBasis d).coord S := by
    refine (monomialBasis d).ext fun T => ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, siteScaleBy_monomial,
      LinearMap.smul_apply, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply]
    split_ifs with hT
    · subst hT
      rfl
    · simp
  exact LinearMap.congr_fun h Y

/-- Index of the black site generator in the split color carrier. -/
def siteBlackIndex (i : Fin d) : Fin (2 * d) := i.castLE (by omega)
/-- Index of the white site generator in the split color carrier. -/
def siteWhiteIndex (i : Fin d) : Fin (2 * d) := ⟨d + i.val, by omega⟩

private theorem siteScaleBy_eq_colourMap (f : Fin (2 * d) → ℂ) :
    siteScaleBy f = ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (fun i j => if i = j then f (siteBlackIndex i) else 0)
      (fun i j => if i = j then f (siteWhiteIndex i) else 0)) := by
  classical
  unfold siteScaleBy
  congr 1
  refine (Pi.basisFun ℂ (Fin (2 * d))).ext fun j => ?_
  rw [Module.Basis.constr_basis]
  by_cases hj : j.val < d
  · let i : Fin d := ⟨j.val, hj⟩
    have he : siteBlackIndex i = j := Fin.ext rfl
    have hb : (Pi.basisFun ℂ (Fin (2 * d))) j = blackVector i := by
      rw [← he, Pi.basisFun_apply]
      rfl
    rw [hb, firstStepGaussianLinearGeneratorMap_black, he]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · let i : Fin d := ⟨j.val - d, by have := j.isLt; omega⟩
    have he : siteWhiteIndex i = j := Fin.ext (by dsimp [siteWhiteIndex, i]; omega)
    have hb : (Pi.basisFun ℂ (Fin (2 * d))) j = whiteVector i := by
      rw [← he, Pi.basisFun_apply]
      rfl
    rw [hb, firstStepGaussianLinearGeneratorMap_white, he]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Generator-dependent weights transfer across the connected expansion
and multiply the two ends of each actual shell line. -/
theorem siteLogCoefficient_siteScaleBy (C : Matrix (Fin d) (Fin d) ℂ)
    (f : Fin (2 * d) → ℂ) (Y : Algebra d) (n : ℕ) :
    siteLogCoefficient C (siteScaleBy f Y) n =
      siteScaleBy f (siteLogCoefficient
        (Matrix.of fun i j => f (siteBlackIndex i) * C i j * f (siteWhiteIndex j)) Y n) := by
  classical
  rw [siteScaleBy_eq_colourMap, siteLogCoefficient_map]
  congr 2
  ext i j
  simp only [Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Writing the engineering and derivative factors as generator scales
leaves a single area factor (s^{-2}) outside the rooted activity. -/
theorem rootedJetActivity_eq_scaled {s : ℝ} (hs : 0 < s)
    (order : Fin (2 * d) → ℕ) (w : Finset (Fin (2 * d)) → ℝ≥0∞)
    (Y : Algebra d) (g : Fin (2 * d)) :
    rootedJetActivity s order w Y g =
      ENNReal.ofReal ((s ^ 2)⁻¹) *
        ∑ S ∈ Finset.univ.filter (fun S => g ∈ S),
          ENNReal.ofReal ‖(monomialBasis d).coord S
            (siteScaleBy (fun i => ((Real.sqrt s * s ^ order i : ℝ) : ℂ)) Y)‖ * w S := by
  classical
  rw [rootedJetActivity, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hprod : (∏ i ∈ S, ‖((Real.sqrt s * s ^ order i : ℝ) : ℂ)‖) =
      s ^ ((S.card : ℝ) / 2) * s ^ (∑ i ∈ S, order i) := by
    have hn (i : Fin (2 * d)) :
        ‖((Real.sqrt s * s ^ order i : ℝ) : ℂ)‖ = Real.sqrt s * s ^ order i :=
      by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [hn, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, show (1 / (2 : ℝ)) * S.card =
      (S.card : ℝ) / 2 by ring]
  rw [coord_siteScaleBy, norm_mul, norm_prod, hprod, Module.Basis.coord_apply]
  simp only [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg s))]
  apply congrArg (· * w S)
  apply congrArg ENNReal.ofReal
  rw [Real.rpow_sub hs, Real.rpow_two]
  ring

end TiltedIsing.Impl.Reference.SiteCluster
