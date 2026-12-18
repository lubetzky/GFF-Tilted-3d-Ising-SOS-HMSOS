-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorGroupedTwist
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLineOrientation
public import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Finite-size bound inside the actual BBF interpolation

The grouped comparison uses the same minimum-path matrix on the two
sides of the Wick cube integral. The selected lines may run in either
orientation. The bound is on the complete signed product, including
the residual determinant, before summation over histories.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The same grouped-lift estimate with the decay exponent bounded by an incoming reserve. -/
theorem norm_integral_wickResidual_signed_defect_le_of_groupedLift_of_decayCap
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {r q : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (X : Fin (r+1) → Finset (ℝ × ℝ)) (anchor : Fin (r+1) → ℝ × ℝ)
        (a d : Fin r → ℝ × ℝ),
        (∀ i, anchor i ∈ X i) →
        (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, d j ∈ X j.succ) →
      ∀ (b₀ w₀ : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
        (x y : Fin q → TaylorLiftSite),
        (∀ i, (x i).position ∈ X (b₀ i)) → (∀ i, (y i).position ∈ X (w₀ i)) →
      ∀ {L : ℝ}, 1 ≤ L →
      ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder)
        (flip : Fin r → Bool),
      let p := groupedLiftPoint T L anchor a d
      let R := groupedLiftPeriod T L anchor a d
      let x' i := { x i with position := p (b₀ i) (x i).position }
      let y' i := { y i with position := p (w₀ i) (y i).position }
      let α i := R (b₀ (contractionResidualBlack h i)) (x (contractionResidualBlack h i)).position
      let β i := R (w₀ (contractionResidualWhite h i)) (y (contractionResidualWhite h i)).position
      let ε j := imageSign (R j.succ (d j) - R (firstTreeLabelledParent T j) (a j))
      let s := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
      let D j := nearestTaylorDisplacement L (d j - a j)
      let E := Matrix.of (fun _ _ : Fin q => (1 : ℂ))
      let A := taylorLiftMatrix P c0 z E x y (torusProbeKernel c0 L)
      let B := taylorLiftMatrix P c0 z E x' y' shellInverseFourierInterpolation
      let m j := P.taylorShellSymbol c0 z (w j) (o j) (o' j)
      let dir j (v : ℝ × ℝ) := if flip j then -v else v
      let cube := Set.Icc (fun _ : T.val => (0 : ℝ)) (fun _ => 1)
      ‖∫ t in cube,
        (wickResidualMatrix T.val b₀ w₀ A t h).det *
          (∏ j, torusProbeKernel c0 L (m j) (dir j (d j - a j))) -
        s * ((wickResidualMatrix T.val b₀ w₀ B t h).det *
          ∏ j, shellInverseFourierInterpolation (m j) (dir j (D j)))‖ ≤
        ((r : ℝ) + ((q - T.val.toList.length : ℕ) : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖) := by
  obtain ⟨C, b, K, hC, hb, hbcap, hK, hbound⟩ := norm_taylorTreeDet_signed_defect_le_of_groupedLift_of_decayCap P c0 hc hcap
  refine ⟨C, b, K, hC, hb, hbcap, hK, ?_⟩
  intro r q T X anchor a d hanchor ha hd b₀ w₀ h x y hx hy L hL z hz χ o o' flip
  intro p R x' y' α β ε s D E A B m dir cube
  classical
  let l := contractionResidualBlack h
  let w := contractionResidualWhite h
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
    (fun e => e.1.2) T.val
  let u := forestEdgeParameters (fun e : ForestPair (Fin (r+1)) => e.1.1)
    (fun e => e.1.2) T.val
  let μ := volume.restrict cube
  letI : IsFiniteMeasure μ := ⟨by simp [μ, cube, Real.volume_Icc_pi]⟩
  let F (t : T.val → ℝ) :=
    (wickResidualMatrix T.val b₀ w₀ A t h).det *
      (∏ j, torusProbeKernel c0 L (m j) (dir j (d j - a j))) -
    s * ((wickResidualMatrix T.val b₀ w₀ B t h).det *
      ∏ j, shellInverseFourierInterpolation (m j) (dir j (D j)))
  let M := ((r : ℝ) + ((q - T.val.toList.length : ℕ) : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖)
  have hpoint (t : T.val → ℝ) : ‖F t‖ ≤ M := by
    obtain ⟨v, hv, hvnorm⟩ := forestInterpolation_exists_complex_unit_gram G (u t)
    let Q := Matrix.of fun i j => ⟪v (b₀ (l i)), v (w₀ (w j))⟫_ℂ
    have hA :
        wickResidualMatrix T.val b₀ w₀ A t h =
          taylorLiftMatrix P c0 z Q (x ∘ l) (y ∘ w) (torusProbeKernel c0 L) := by
      ext i j
      simp only [wickResidualMatrix, A, taylorLiftMatrix, Matrix.of_apply, E, mul_one,
        Q, hv, G, u, l, w, Function.comp_apply]
      ring
    have hB :
        wickResidualMatrix T.val b₀ w₀ B t h =
          taylorLiftMatrix P c0 z Q (x' ∘ l) (y' ∘ w) shellInverseFourierInterpolation := by
      ext i j
      simp only [wickResidualMatrix, B, taylorLiftMatrix, Matrix.of_apply, E, mul_one,
        Q, hv, G, u, l, w, Function.comp_apply]
      ring
    unfold F
    rw [← mul_assoc s,
      P.norm_taylorShellLine_product_defect_flip c0 hc (zero_lt_one.trans_le hL)
        z χ o o' (fun j => d j - a j) D flip, hA, hB, mul_assoc s]
    exact hbound T X anchor a d hanchor ha hd
      (fun i => v (b₀ (l i))) (fun j => v (w₀ (w j)))
      (fun i => (hvnorm _).le) (fun j => (hvnorm _).le)
      (x ∘ l) (y ∘ w) (b₀ ∘ l) (w₀ ∘ w)
      (fun i => hx (l i)) (fun j => hy (w j)) hL hz χ o o'
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hpoint)
  simpa [F, M, cube, μ, Measure.real, Real.volume_Icc_pi] using hnorm

/-- For a fixed Wick choice and common lift, the actual interpolated
product retains the inverse-square finite-size gain. -/
theorem norm_integral_wickResidual_signed_defect_le_of_groupedLift
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ 0 < K ∧
      ∀ {r q : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (X : Fin (r+1) → Finset (ℝ × ℝ)) (anchor : Fin (r+1) → ℝ × ℝ)
        (a d : Fin r → ℝ × ℝ),
        (∀ i, anchor i ∈ X i) →
        (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, d j ∈ X j.succ) →
      ∀ (b₀ w₀ : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
        (x y : Fin q → TaylorLiftSite),
        (∀ i, (x i).position ∈ X (b₀ i)) → (∀ i, (y i).position ∈ X (w₀ i)) →
      ∀ {L : ℝ}, 1 ≤ L →
      ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder)
        (flip : Fin r → Bool),
      let p := groupedLiftPoint T L anchor a d
      let R := groupedLiftPeriod T L anchor a d
      let x' i := { x i with position := p (b₀ i) (x i).position }
      let y' i := { y i with position := p (w₀ i) (y i).position }
      let α i := R (b₀ (contractionResidualBlack h i)) (x (contractionResidualBlack h i)).position
      let β i := R (w₀ (contractionResidualWhite h i)) (y (contractionResidualWhite h i)).position
      let ε j := imageSign (R j.succ (d j) - R (firstTreeLabelledParent T j) (a j))
      let s := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
      let D j := nearestTaylorDisplacement L (d j - a j)
      let E := Matrix.of (fun _ _ : Fin q => (1 : ℂ))
      let A := taylorLiftMatrix P c0 z E x y (torusProbeKernel c0 L)
      let B := taylorLiftMatrix P c0 z E x' y' shellInverseFourierInterpolation
      let m j := P.taylorShellSymbol c0 z (w j) (o j) (o' j)
      let dir j (v : ℝ × ℝ) := if flip j then -v else v
      let cube := Set.Icc (fun _ : T.val => (0 : ℝ)) (fun _ => 1)
      ‖∫ t in cube,
        (wickResidualMatrix T.val b₀ w₀ A t h).det *
          (∏ j, torusProbeKernel c0 L (m j) (dir j (d j - a j))) -
        s * ((wickResidualMatrix T.val b₀ w₀ B t h).det *
          ∏ j, shellInverseFourierInterpolation (m j) (dir j (D j)))‖ ≤
        ((r : ℝ) + ((q - T.val.toList.length : ℕ) : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖) := by
  obtain ⟨C, b, K, hC, hb, _, hK, h⟩ :=
    norm_integral_wickResidual_signed_defect_le_of_groupedLift_of_decayCap P c0 hc (show (0 : ℝ) < 1 by norm_num)
  exact ⟨C, b, K, hC, hb, hK, h⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
