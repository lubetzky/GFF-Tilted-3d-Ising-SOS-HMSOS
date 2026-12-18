-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardNativeAddition
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import all TiltedIsing.Impl.Reference.GMT20UVTreeComparison
import TiltedIsing.Impl.Reference.C3AnnularCanonicalProjection
import Mathlib.Tactic

/-! # Restoring the finite C.3 tested density

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. The original masks and
ordered field slots survive the passage through the finite colour algebra.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Returning from the finite colour algebra retains both masks and the
original ordering of the fields in a tested density. -/
theorem packet7C3_restore_testedDensity (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (N : ℤ) (ω : ℤˣ) (a : (ℤ × ℤ) → ℂ) :
    let m := irDim (gmt20NativeUVRadius N) L
    let A := ExteriorAlgebra.map (gmt20NativeUVExternalGen m)
    let Y := packet7C3WardTestedDensity G g L N ω a
    A (gmt20NativeUVBareColourMap m Y) = Y := by
  classical
  intro m A Y
  let F := A.comp (gmt20NativeUVBareColourMap m)
  have hmode (p : Bool) (n : ℤ × ℤ) :
      F (phiMode (gmt20NativeUVRadius N) L p n ω) =
        phiMode (gmt20NativeUVRadius N) L p n ω := by
    unfold phiMode
    split_ifs
    · exact nativeUVExternal_restore_phi p _
    · exact map_zero F
  change F Y = Y
  simp only [Y, packet7C3WardTestedDensity, packet7C3WardDensityMode, map_sum, map_smul,
    apply_ite F, map_mul, map_zero, hmode]

private noncomputable def wardFiniteUVRead (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) :=
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius G
  (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile c L N))

private noncomputable def wardFiniteRetainedRead (G : AdaptedInfraredCutoffData) (L : ℝ) :=
  scalarPart.comp ((partialWick (packet7C3RetainedCovariance G L 0)).comp substitute.toLinearMap)

private noncomputable def wardFiniteNativeRead (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) :=
  (wardFiniteRetainedRead G L).comp ((wardFiniteUVRead G L N).comp substitute.toLinearMap)

/-- Full native UV covariance, with the retained diagonal added in the
original native mode order. -/
@[expose] noncomputable def packet7C3WardNativeFullMatrix
    (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) :
    Matrix (Fin (irDim (gmt20NativeUVRadius N) L)) (Fin (irDim (gmt20NativeUVRadius N) L)) ℂ :=
  Matrix.diagonal fun i =>
    let n := (irEquiv (gmt20NativeUVRadius N) L).symm i
    gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile (packet7InitialRadius G) L N i +
      packet7C3WardRetainedModeCovariance G L n.1.val n.2

private theorem wardFiniteNativeRead_external (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    (X : Algebra (irDim (gmt20NativeUVRadius N) L)) :
    wardFiniteNativeRead G L N
      (ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim (gmt20NativeUVRadius N) L)) X) =
      gaussianCovarianceFunctional (packet7C3WardNativeFullMatrix G L N) X := by
  simpa only [wardFiniteNativeRead, wardFiniteRetainedRead, wardFiniteUVRead, packet7C3WardNativeFullMatrix,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply] using packet7C3WardNativeGaussian_addition G L N X

private theorem wardFiniteNativeRead_restored
    (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) (Z : Alg (irDim (gmt20NativeUVRadius N) L))
    (hZ : ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim (gmt20NativeUVRadius N) L))
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L) Z) = Z) :
    wardFiniteNativeRead G L N Z =
      gaussianCovarianceFunctional (packet7C3WardNativeFullMatrix G L N)
        (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L) Z) :=
  (congrArg (wardFiniteNativeRead G L N) hZ).symm.trans (wardFiniteNativeRead_external G L N _)

private theorem wardSubstitute_expTrunc {m : ℕ} (X : Alg m) :
    substitute (expTrunc X) = expTrunc (substitute X) := by
  simp only [expTrunc, map_sum, map_smul, map_pow]

/-- Recombine the actual tested finite weight at zero stop. The two labels
are independent, and the four Gaussian arguments retain their native
multiplication order before the connected subtraction. -/
theorem packet7C3WardFiniteMoments_eq_nativeGaussian
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    let P := packet7C3Parameters G
    let b := gmt20NativeUVRadius N
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
    let U := expTrunc V
    let X := packet7C3WardTestedDensity G g L N ω₁ a₁
    let Y := packet7C3WardTestedDensity G g L N ω₂ a₂
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let R := scalarPart.comp ((partialWick (packet7C3RetainedCovariance G L 0)).comp substitute.toLinearMap)
    let M Z := gaussianCovarianceFunctional (packet7C3WardNativeFullMatrix G L N)
      (gmt20NativeUVBareColourMap (irDim b L) Z)
    R W.ordinary = M U ∧ R W.left = M (U*X) ∧ R W.right = M (U*Y) ∧ R W.mixed = M (U*X*Y) := by
  intro P b V U X Y W R M
  let B := gmt20NativeUVBareColourMap (irDim b L)
  let F := (ExteriorAlgebra.map (gmt20NativeUVExternalGen (irDim b L))).comp B
  let E := wardFiniteUVRead G L N
  have hV : F V = V := packet7C3_restore_uvVertex G g L N
  have hU : F U = U := by simp only [U, expTrunc, map_sum, map_smul, map_pow, hV]
  have hX : F X = X := packet7C3_restore_testedDensity G g L N ω₁ a₁
  have hY : F Y = Y := packet7C3_restore_testedDensity G g L N ω₂ a₂
  have hread (Z : Alg (irDim b L)) (hZ : F Z = Z) :
      R (E (substitute Z)) = M Z := by
    have h := wardFiniteNativeRead_restored G L N Z hZ
    simpa only [R, E, M, wardFiniteNativeRead, wardFiniteRetainedRead, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply] using h
  have h₀ : W.ordinary = E (expTrunc (substitute V)) := rfl
  have h₁ : W.left = E (expTrunc (substitute V) * substitute X) := rfl
  have h₂ : W.right = E (expTrunc (substitute V) * substitute Y) := rfl
  have h₁₂ : W.mixed = E (expTrunc (substitute V) * substitute X * substitute Y) := rfl
  have hs : substitute U = expTrunc (substitute V) := wardSubstitute_expTrunc V
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₀, ← hs]
    exact hread U hU
  · rw [h₁, ← hs, ← map_mul substitute]
    exact hread (U*X) (by rw [map_mul, hU, hX])
  · rw [h₂, ← hs, ← map_mul substitute]
    exact hread (U*Y) (by rw [map_mul, hU, hY])
  · rw [h₁₂, ← hs, ← map_mul substitute, ← map_mul substitute]
    exact hread (U*X*Y) (by rw [map_mul, map_mul, hU, hX, hY])

end TiltedIsing.Impl.Reference
