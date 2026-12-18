-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardFiniteMoments
public import TiltedIsing.Impl.Reference.C3WardCarrierExponential
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Guarded finite two-label Ward readout at the first stop

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. Match the polynomial moments before
taking the connected subtraction, with both labels retained.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardNativeFull_read_exp
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (Z : Alg (irDim (gmt20NativeUVRadius N) L)) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let b := gmt20NativeUVRadius N
    let B := gmt20NativeUVBareColourMap (irDim b L)
    let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp B
    let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
    gaussianCovarianceFunctional (packet7C3WardNativeFullMatrix G L N) (B (expTrunc V * Z)) =
      referenceLatticeCarrierWardInsertion D (g / (P.discriminant : ℂ))
        (gmt20NativeUVTransfer packet7Gaussian L) (F Z) := by
  intro P D b B F V
  have h : gaussianCovarianceFunctional (packet7C3WardNativeFullMatrix G L N) (B (expTrunc V * Z)) =
      gaussianCovarianceFunctional (referenceLatticeCarrierFullCovariance D) (F (expTrunc V * Z)) := by
    simpa only [F, AlgHom.comp_apply, packet7C3WardNativeFullMatrix] using
      (packet7C3WardCarrierGaussian_eq_native G hχ L hL hB N (B (expTrunc V * Z))).symm
  rw [h]
  exact packet7C3WardCarrierGaussian_read_exp G hχ packet7Gaussian g L hL hB N Z

/-- At fixed period and UV cutoff the two labelled native scalar
contributions give the connected Ward covariance at the first stop.
The two individually reversed pair signs cancel in the bilinear readout. -/
theorem packet7C3WardFiniteZeroStop_eq_carrier_of_guards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let q := referenceLatticeCarrierWardInsertion D (g / (P.discriminant : ℂ))
      (gmt20NativeUVTransfer packet7Gaussian L)
    let J ω (Jhat : (ℝ × ℝ) → ℂ) := packet7C3WardLabelCalibration G g ω •
      ∑ k ∈ packet7C3WardTransferSet L N, Jhat (P.chart (packet7C3WardPeriodicMode L k)) •
        referenceLatticeCarrierDensityFourier D (decide (ω = 1)) k
    let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
    let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let cov := packet7C3RetainedCovariance G L 0
    let T := packet7C3IntegrateMarks cov (logNormalized W.ordinary) W.normalizedMarks
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
      scalarPart W.mixedLog + scalarPart T.mixedLog =
        q (J ω₁ Jhat₁ * J ω₂ Jhat₂) / q 1 -
          (q (J ω₁ Jhat₁) / q 1) * (q (J ω₂ Jhat₂) / q 1) := by
  intro P D q J a₁ a₂ W cov T hW hT
  let R := (partialWick cov).comp substitute.toLinearMap
  let U : Packet7C3MarkedWeight _ := ⟨R W.ordinary, R W.left, R W.right, R W.mixed⟩
  let b := gmt20NativeUVRadius N
  let F := (ExteriorAlgebra.map (packet7C3WardCarrierFieldMap G L hB N)).comp
    (gmt20NativeUVBareColourMap (irDim b L))
  let V := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
  let X := packet7C3WardTestedDensity G g L N ω₁ a₁
  let Y := packet7C3WardTestedDensity G g L N ω₂ a₂
  let M Z := gaussianCovarianceFunctional (packet7C3WardNativeFullMatrix G L N)
    (gmt20NativeUVBareColourMap (irDim b L) Z)
  have hX : F X = -J ω₁ Jhat₁ := by
    simpa only [J, neg_smul] using
      packet7C3WardCarrierFieldMap_periodizedDensity G hχ g L hL hB N ω₁ Jhat₁
  have hY : F Y = -J ω₂ Jhat₂ := by
    simpa only [J, neg_smul] using
      packet7C3WardCarrierFieldMap_periodizedDensity G hχ g L hL hB N ω₂ Jhat₂
  have hM (Z : Alg (irDim b L)) : M (expTrunc V * Z) = q (F Z) :=
    wardNativeFull_read_exp G hχ g L hL hB N Z
  have hneg (Z : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
      q (-Z) = -q Z := by
    simp only [q, referenceLatticeCarrierWardInsertion, mul_neg,
      ← gaussianExpectationLinearMap_apply, map_neg]
  obtain ⟨h₀,h₁,h₂,h₁₂⟩ := packet7C3WardFiniteMoments_eq_nativeGaussian G g L N ω₁ ω₂ a₁ a₂
  have hU₀ : scalarPart U.ordinary = q 1 :=
    h₀.trans (by simpa only [mul_one, map_one] using hM (1 : Alg (irDim b L)))
  have hU₁ : scalarPart U.left = -q (J ω₁ Jhat₁) := h₁.trans ((hM X).trans (by rw [hX, hneg]))
  have hU₂ : scalarPart U.right = -q (J ω₂ Jhat₂) := h₂.trans ((hM Y).trans (by rw [hY, hneg]))
  have hU₁₂ : scalarPart U.mixed = q (J ω₁ Jhat₁ * J ω₂ Jhat₂) :=
    h₁₂.trans ((congrArg M (mul_assoc (expTrunc V) X Y)).trans
      ((hM (X*Y)).trans (by rw [map_mul, hX, hY, neg_mul_neg])))
  have hT₀ : T.ordinary = (scalarPart W.ordinary)⁻¹ • U.ordinary := by
    change partialWick cov (expTrunc (substitute (logNormalized W.ordinary))) = _
    have hsub : expTrunc (substitute (logNormalized W.ordinary)) =
        substitute (expTrunc (logNormalized W.ordinary)) := by
      simp only [expTrunc, map_sum, map_smul, map_pow]
    rw [hsub, expTrunc_logNormalized hW, map_smul, map_smul]
    rfl
  have hU : scalarPart U.ordinary ≠ 0 := by
    intro hz
    apply hT
    rw [hT₀, map_smul, hz, smul_zero]
  rw [← packet7C3WardFiniteZeroStop_split_of_guards G g L N ω₁ ω₂ a₁ a₂ hW hT,
    U.scalarPart_mixedLog hU, hU₀,hU₁,hU₂,hU₁₂, neg_div, neg_div, neg_mul_neg]

end TiltedIsing.Impl.Reference
