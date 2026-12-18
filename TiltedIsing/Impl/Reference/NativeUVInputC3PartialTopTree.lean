-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.Reference.NativeUVInputC3TreeIntegral
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellResidualGram
import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient

/-! # Rooted Haar integration through the transported partial top shell -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At the lower endpoint of the partial top shell the full-carrier
spatial band is the active-annulus kernel. The extension by zero adds
no modes to a contraction. -/
theorem nativeUVC3TopSpatialBand_top_eq_shell
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (M : ℕ)
    (ω : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopSpatialBand L hL t M M ω x = nativeUVC3TopShellKernel L hL t M ω x := by
  classical
  unfold nativeUVC3TopSpatialBand nativeUVC3TopShellKernel nativeUVC3TopShellActive
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change nativeUVC3TopShellMultiplier L t M ω k.val * _ = _
  by_cases hk : nativeUVC3TopCutoff L t M k.val ≠ nativeUVC3ScaleCutoff L M k.val
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk]
    have hz : nativeUVC3TopShellMultiplier L t M ω k.val = 0 := by
      change ((nativeUVC3TopCutoff L t M k.val - nativeUVC3ScaleCutoff L M k.val : ℝ) : ℂ) / _ = 0
      rw [not_ne_iff.mp hk, sub_self, Complex.ofReal_zero, zero_div]
    rw [hz, zero_mul]

/-- The weighted absolute line of the partial top shell, on the torus
displacement used in Haar integration. -/
noncomputable def nativeUVC3TopShellEdgeMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : NativeUVC3TopDilation) (M : ℕ)
    (ω : Bool) (κ : ℝ) (z : ReferenceUVSquareTorus L) : ℝ≥0∞ :=
  let x := referenceUV_squareCellLift L z
  ENNReal.ofReal (‖nativeUVC3TopShellKernel L hL t M ω x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖)))

/-- The rooted line cost has the exact norm of the lifted partial-top
line, with the edge factor. The signed line still has its
antiperiodic image factor. -/
theorem nativeUVC3TopShellEdgeMass_eq
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : NativeUVC3TopDilation) (M : ℕ)
    (ω : Bool) (κ : ℝ) (a b : ℝ × ℝ) :
    nativeUVC3TopShellEdgeMass L hL t M ω κ (referenceUV_toSquareTorus L (a-b)) =
      ENNReal.ofReal (‖nativeUVC3TopShellKernel L hL t M ω (a-b)‖ *
        referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus L a)
          (referenceUV_toSquareTorus L b)) := by
  let x := a-b
  let y := referenceUV_squareCellLift L (referenceUV_toSquareTorus L x)
  let k := referenceUV_liftImageIndex L x y
  have hy : y = x + referenceUV_imageDisplacement L k :=
    referenceUV_add_image_of_quotient_eq L x y (referenceUV_squareCellLift_quotient L _)
  have hnorm : ‖nativeUVC3TopShellKernel L hL t M ω y‖ =
      ‖nativeUVC3TopShellKernel L hL t M ω x‖ := by
    rw [← nativeUVC3TopSpatialBand_top_eq_shell, ← nativeUVC3TopSpatialBand_top_eq_shell,
      hy, nativeUVC3TopSpatialBand_add_image, norm_mul]
    have hs : ‖referenceDensityTorusImageSign k‖ = 1 := by
      unfold referenceDensityTorusImageSign
      split_ifs <;> simp
    rw [hs, one_mul]
  have he : referenceUV_toSquareTorus L (a-b) =
      referenceUV_toSquareTorus L a - referenceUV_toSquareTorus L b :=
    Prod.ext (AddCircle.coe_sub L a.1 b.1) (AddCircle.coe_sub L a.2 b.2)
  simp only [nativeUVC3TopShellEdgeMass, referenceUV_steinerEdgeWeight]
  rw [hnorm, referenceUV_squareCellLift_norm L hL, he, dist_eq_norm]

/-- The geometric spatial weight is paid once per input block and once
per tree edge when the actual partial top shell is integrated. -/
theorem nativeUVC3TopShellTree_integral_le
    {n : ℕ} {I : Fin (n+1) → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {J : Type*} [Fintype J]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : NativeUVC3TopDilation) (M : ℕ)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (a : ∀ i : {i : Fin (n+1) // i ≠ root}, I (p i))
    (b : ∀ i : {i : Fin (n+1) // i ≠ root}, I i.val)
    (ω : {i : Fin (n+1) // i ≠ root} → Bool) (keep : J → Σ i, I i)
    (μ : ∀ i, Measure (I i → ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    let G := ReferenceUVSquareTorus L
    let R := fun (c : (Fin (n+1) → G) × (∀ i, I i → ℝ × ℝ)) i =>
      referenceUV_restoreLift L (c.1 i,c.2 i)
    (∫⁻ c, referenceUV_torusSteinerWeight L κ (fun j => R c (keep j).1 (keep j).2) *
        (∏ i : {i : Fin (n+1) // i ≠ root},
          ‖nativeUVC3TopShellKernel L hL t M (ω i)
            (R c i.val (b i) - R c (p i) (a i))‖ₑ)
      ∂(Measure.pi (fun _ : Fin (n+1) => (volume : Measure G))).prod (Measure.pi μ)) ≤
      (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        ((volume : Measure G) Set.univ *
          ∏ i : {i : Fin (n+1) // i ≠ root},
            ∫⁻ z, nativeUVC3TopShellEdgeMass L hL t M (ω i) κ z ∂volume) := by
  apply nativeUV_torusShellTree_integral_le_of_edgeMass L κ hκ (nativeUVC3TopShellKernel L hL t M)
    (fun chirality => nativeUVC3TopShellEdgeMass L hL t M chirality κ) _ _ root rank hr p hp a b ω keep μ
  · intro chirality
    let F := fun x : ℝ × ℝ => ‖nativeUVC3TopShellKernel L hL t M chirality x‖ *
      ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))
    have hF : Continuous F := by unfold F nativeUVC3TopShellKernel referenceDensityTorusRawFourierPhase; fun_prop
    exact hF.measurable.ennreal_ofReal.comp (referenceUV_squareCellLift_measurable L)
  · intro chirality
    exact nativeUVC3TopShellEdgeMass_eq L hL t M chirality κ

/-- The edge cost at top depth (M+1) satisfies the same scale
bound (C2^{-(M+1)}) as an integer shell with an enlarged constant. -/
theorem nativeUVC3TopShellEdgeMass_le (ω : Bool) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (t : NativeUVC3TopDilation) (M : ℕ) (κ : ℝ),
        1 ≤ L → κ ≤ κ₀ →
        (∫⁻ z, nativeUVC3TopShellEdgeMass L hL t M ω κ z ∂volume) ≤
          ENNReal.ofReal (C * ((2 : ℝ)^(M+1))⁻¹) := by
  obtain ⟨κ₀, C, hκ, hC, H⟩ := nativeUVC3TopShell_weightedHaarMass ω
  refine ⟨κ₀, 2*C, hκ, by positivity, ?_⟩
  intro L _ hL t M κ hside hκ'
  have hscale : (2*C) * ((2 : ℝ)^(M+1))⁻¹ = C * ((2 : ℝ)^M)⁻¹ := by
    rw [pow_succ, mul_inv_rev]
    ring
  rw [hscale]
  exact H L hL t M κ hside hκ'

/-- The exact partial-top occurrence covariance admits the same
residual Gram budget as an integer shell at depth `M+1`. The estimate
keeps the surviving wedge readout of the original marked tree. -/
theorem nativeUVC3TopShellMarkedCoefficient_le
    {V : Type*} [Fintype V] [LinearOrder V] {m d f : ℕ}
    (L : ℝ) (hL : 0 < L) (hside : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M : ℕ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (A : GaussianOccurrenceFamily V (m+m+f))
    (e : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let C := nativeUVC3TopOccurrenceCovariance L hL top M M χ ψ x y
    ‖gaussianMarkedTreeCoefficient A id id e C u‖ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        A.blackVertex A.whiteVertex,
        (‖contractionCovarianceProduct C H‖ *
          (1000 * (2 : ℝ)^(M+1))^(m-S.toList.length)) *
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ f e)‖ := by
  classical
  intro C
  have hwick : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  have hΓ : 1700 * (2 : ℝ)^M ≤ 1000 * (2 : ℝ)^(M+1) := by
    rw [pow_succ, mul_comm ((2 : ℝ)^M), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have heq : C = Matrix.of (fun i j => if χ i = ψ j then
      -nativeUVC3TopShellKernel L hL top M (χ i) (x i-y j) else 0) := by
    ext i j
    simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply,
      nativeUVC3TopSpatialBand_top_eq_shell]
  unfold gaussianMarkedTreeCoefficient
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  have hH : ‖(contractionHistorySign H : ℂ)‖ = 1 :=
    firstTree_unitSign_norm (contractionHistorySign H)
  simp only [Matrix.submatrix_id_id, map_smul, norm_smul, norm_mul, hwick, hH, mul_one, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [heq]
  exact (nativeUVC3TopShellResidualIntegral_le L hL hside top M χ ψ x y
    S A.blackVertex A.whiteVertex H).trans (pow_le_pow_left₀ (by positivity) hΓ _)

end TiltedIsing.Impl.Reference
