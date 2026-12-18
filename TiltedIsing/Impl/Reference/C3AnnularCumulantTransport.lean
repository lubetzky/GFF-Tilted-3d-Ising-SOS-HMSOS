-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
public import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import Mathlib.Tactic

/-! # Signed transport of finite labelled C.3 cumulants -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The actual native UV covariance is the pullback of the negative
canonical band under the signed field change. Every labelled cumulant,
including those with two separate point insertions, uses that same
change of fields. The external probes are fixed by the map. -/
theorem packet7C3_uvJointCumulant_eq_top_of_dilation
    {V : Type*} [Fintype V] [LinearOrder V] {d : ℕ}
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (X : V → GaussianExternalAlgebra (irDim (gmt20NativeUVRadius ((M : ℤ)+k+1)) L) d) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let e := fun i => referenceDensityTorusFieldModeEquiv T (mul_pos hs hL) (M+1)
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M ((irEquiv (gmt20NativeUVRadius N) L).symm i))
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let B := fun i j => if e i = j then -a else 0
    let W := fun i j => if e i = j then a else 0
    let F := ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
    gaussianCovarianceJointCumulant (-nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M)
      (fun i => F (X i)) =
      gaussianCovarianceJointCumulant
        (Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N)) X := by
  classical
  intro s P N T e a B W F
  let C := nativeUVC3TopBandCovariance T (mul_pos hs hL) top 0 M
  have hP : 0 < P.sqrtDisc := P.sqrtDisc_pos
  have hss : 0 < s := hs
  have ha : a*a = ((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹ := by
    dsimp only [a]
    rw [← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hmat : (Matrix.of fun i j => ∑ p, ∑ q, B i p * (-C) p q * W j q) =
      Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius G) L N) := by
    rw [packet7C3_uvCovariance_eq_topSubmatrix G L hL k hs hk top M htop]
    ext i j
    simp only [B, W, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      smul_eq_mul, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    change -a * (-C (e i) (e j)) * a = _ * C (e i) (e j)
    rw [← ha]
    ring
  exact (referenceUV_covarianceCumulant_linear (-C) B W X).trans
    (congrArg (fun D => gaussianCovarianceJointCumulant D X) hmat)

end TiltedIsing.Impl.Reference
