-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedLowLineMass
public import TiltedIsing.Impl.RG.FiniteWindowStagedGram
import TiltedIsing.Impl.RG.ForestFormulaTensor
import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion

/-! # Gram bound on residual determinants at the joint stop -/

public section

open scoped BigOperators InnerProductSpace TensorProduct

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The residual forest interpolation preserves the two endpoint
Gram norms of a diagonal covariance. -/
theorem norm_wickResidualDet_stagedCovPair_le
    {V : Type*} [Fintype V] [LinearOrder V] {m q : ℕ}
    (g : Fin m → ℂ) (J J' : Fin q → Gen m)
    (S : Finset (ForestPair V)) (b w : Fin q → V) (z : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    let C := Matrix.of fun i l : Fin q => stagedCovPair g (J i) (J' l)
    let B := contractionResidualBlack h
    let W := contractionResidualWhite h
    ‖(wickResidualMatrix S b w C z h).det‖ ≤
      (∏ l, Real.sqrt (∑ i, ‖g i‖ * ‖J (B l) (phiIdx i false)‖ ^ 2)) *
        ∏ k, Real.sqrt (∑ i, ‖g i‖ * ‖J' (W k) (phiIdx i true)‖ ^ 2) := by
  intro C B W
  let u : Fin q → EuclideanSpace ℂ (Fin m) := fun l =>
    WithLp.toLp 2 (fun i => (starRingEnd ℂ) (J l (phiIdx i false)) * (Real.sqrt ‖g i‖ : ℂ))
  let v : Fin q → EuclideanSpace ℂ (Fin m) := fun k =>
    WithLp.toLp 2 (fun i => (g i / (Real.sqrt ‖g i‖ : ℂ)) * J' k (phiIdx i true))
  have hent (l k) : ⟪u l, v k⟫_ℂ = C l k := by
    simp only [C, Matrix.of_apply, stagedCovPair, PiLp.inner_apply, u, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    by_cases hg : g i = 0
    · simp [hg]
    · have hs : (Real.sqrt ‖g i‖ : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 (norm_pos_iff.2 hg)).ne'
      field_simp
  have hu (l) : ‖u l‖ = Real.sqrt (∑ i, ‖g i‖ * ‖J l (phiIdx i false)‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (norm_nonneg _)]
    ring
  have hv (k) : ‖v k‖ = Real.sqrt (∑ i, ‖g i‖ * ‖J' k (phiIdx i true)‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow, Real.sq_sqrt (norm_nonneg _)]
    by_cases hg : ‖g i‖ = 0
    · simp [hg]
    · field_simp
  obtain ⟨e, hE, hNorm⟩ := forestInterpolation_tensor_gram
    (H := EuclideanSpace ℂ (Fin m))
    (forestEdgeSetGraph (fun f : ForestPair V => f.1.1) (fun f => f.1.2) S)
    (forestEdgeParameters (fun f : ForestPair V => f.1.1) (fun f => f.1.2) S z)
  let U (l : Fin (q - S.toList.length)) := u (B l) ⊗ₜ[ℂ] e (b (B l))
  let V' (k : Fin (q - S.toList.length)) := v (W k) ⊗ₜ[ℂ] e (w (W k))
  have hEq : wickResidualMatrix S b w C z h = Matrix.of (fun l k => ⟪U l, V' k⟫_ℂ) := by
    ext l k : 1
    simp only [Matrix.of_apply, U, V', hE, hent, wickResidualMatrix, B, W]
    exact mul_comm _ _
  rw [hEq]
  simpa only [U, V', hNorm, hu, hv] using gramHadamardNode _ U V'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
