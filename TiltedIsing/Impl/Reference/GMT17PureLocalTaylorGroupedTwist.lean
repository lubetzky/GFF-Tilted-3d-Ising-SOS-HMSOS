-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftComparison
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftTwist

/-! # Signed shell products on the common block lift

The selected lines and every row and column of the residual determinant
use the same occurrence periods. Their signs can be pulled out of the
whole BBF product before taking the finite-size defect.
-/

public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The whole unlifted torus product equals the common-lift product
times the signs of all its contracted occurrences. The sign has
unit modulus, so the same lift bound applies to the signed defect. -/
theorem norm_taylorTreeDet_sub_eq_groupedLift
    (P : GMT20Parameters) (c0 : ℝ) {L : ℝ} (hL : L ≠ 0) {r n : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (anchor : Fin (r+1) → ℝ × ℝ) (a b : Fin r → ℝ × ℝ) (z : ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → TaylorLiftSite)
    (bx by' : Fin n → Fin (r+1)) (m : Fin r → (ℝ × ℝ → ℂ)) :
    let p := groupedLiftPoint T L anchor a b
    let q := groupedLiftPeriod T L anchor a b
    let x' i := { x i with position := p (bx i) (x i).position }
    let y' i := { y i with position := p (by' i) (y i).position }
    let α i := q (bx i) (x i).position
    let β i := q (by' i) (y i).position
    let ε j := imageSign (q j.succ (b j) - q (firstTreeLabelledParent T j) (a j))
    let s := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
    let D j := nearestTaylorDisplacement L (b j - a j)
    let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
    let A' := taylorLiftMatrix P c0 z B x' y' (torusProbeKernel c0 L)
    let K := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
    ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (b j - a j)) -
        s * (K.det * ∏ j, shellInverseFourierInterpolation (m j) (D j))‖ =
      ‖A'.det * (∏ j, torusProbeKernel c0 L (m j) (D j)) -
        K.det * ∏ j, shellInverseFourierInterpolation (m j) (D j)‖ := by
  dsimp only
  let p := groupedLiftPoint T L anchor a b
  let q := groupedLiftPeriod T L anchor a b
  let x' i := { x i with position := p (bx i) (x i).position }
  let y' i := { y i with position := p (by' i) (y i).position }
  let α i := q (bx i) (x i).position
  let β i := q (by' i) (y i).position
  let ε j := imageSign (q j.succ (b j) - q (firstTreeLabelledParent T j) (a j))
  let D j := nearestTaylorDisplacement L (b j - a j)
  let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
  let A' := taylorLiftMatrix P c0 z B x' y' (torusProbeKernel c0 L)
  let K := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
  let s := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
  have hre (v : Fin (r+1)) (u : TaylorLiftSite) :
      ({ u with position := p v u.position } : TaylorLiftSite).addPeriod L (q v u.position) = u := by
    rcases u with ⟨chirality, order, position⟩
    simp only [TaylorLiftSite.addPeriod, p, q, groupedLiftPoint, sub_add_cancel]
  have hα : (fun i => (x' i).addPeriod L (α i)) = x := funext fun i => hre (bx i) (x i)
  have hβ : (fun i => (y' i).addPeriod L (β i)) = y := funext fun i => hre (by' i) (y i)
  have hdet := congrArg Matrix.det (taylorLiftMatrix_addPeriod P c0 L hL z B x' y' α β)
  rw [hα, hβ, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
  have hline (j : Fin r) :
      torusProbeKernel c0 L (m j) (b j - a j) =
        ε j * torusProbeKernel c0 L (m j) (D j) := by
    rw [torusProbeKernel_sub_eq_groupedLiftPoint T L anchor a b c0 hL (m j)
      (firstTreeLabelledParent T j) j.succ (a j) (b j), groupedLiftPoint_edge]
  have hs : ‖s‖ = 1 := by simp [s, ε, norm_mul, norm_prod, norm_imageSign]
  let V := ∏ j, torusProbeKernel c0 L (m j) (D j)
  let Q := K.det * ∏ j, shellInverseFourierInterpolation (m j) (D j)
  have hprod : A.det * (∏ j, torusProbeKernel c0 L (m j) (b j - a j)) =
      s * (A'.det * V) := by
    change A.det = (∏ i, imageSign (α i)) * A'.det * ∏ j, imageSign (β j) at hdet
    rw [hdet]
    simp_rw [hline]
    rw [Finset.prod_mul_distrib]
    dsimp only [s]
    ring
  change ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (b j - a j)) - s * Q‖ =
    ‖A'.det * V - Q‖
  rw [hprod, ← mul_sub, norm_mul, hs, one_mul]

/-- The same grouped-lift estimate with the decay exponent bounded by an incoming reserve. -/
theorem norm_taylorTreeDet_signed_defect_le_of_groupedLift_of_decayCap
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {r n : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (X : Fin (r+1) → Finset (ℝ × ℝ)) (anchor : Fin (r+1) → ℝ × ℝ)
        (a d : Fin r → ℝ × ℝ),
        (∀ i, anchor i ∈ X i) →
        (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, d j ∈ X j.succ) →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (u v : Fin n → E), (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖v i‖ ≤ 1) →
      ∀ (x y : Fin n → TaylorLiftSite) (bx by' : Fin n → Fin (r+1)),
        (∀ i, (x i).position ∈ X (bx i)) →
        (∀ i, (y i).position ∈ X (by' i)) →
      ∀ {L : ℝ}, 1 ≤ L →
      ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder),
      let p := groupedLiftPoint T L anchor a d
      let q := groupedLiftPeriod T L anchor a d
      let x' i := { x i with position := p (bx i) (x i).position }
      let y' i := { y i with position := p (by' i) (y i).position }
      let α i := q (bx i) (x i).position
      let β i := q (by' i) (y i).position
      let ε j := imageSign (q j.succ (d j) - q (firstTreeLabelledParent T j) (a j))
      let sign := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
      let D j := nearestTaylorDisplacement L (d j - a j)
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
      let S := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (d j - a j)) -
        sign * (S.det * ∏ j, shellInverseFourierInterpolation (m j) (D j))‖ ≤
        ((r : ℝ) + (n : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖) := by
  obtain ⟨C, b, K, hC, hb, hbcap, hK, h⟩ := norm_taylorTreeDet_sub_le_on_groupedLift_of_decayCap P c0 hc hcap
  refine ⟨C, b, K, hC, hb, hbcap, hK, ?_⟩
  intro r n T X anchor a d hanchor ha hd E _ _ u v hu hv x y bx by' hx hy L hL z hz w o o'
  dsimp only
  rw [norm_taylorTreeDet_sub_eq_groupedLift P c0 (by linarith : L ≠ 0) T anchor a d z
    (Matrix.of fun i j => ⟪u i, v j⟫_ℂ) x y bx by'
      (fun j => P.taylorShellSymbol c0 z (w j) (o j) (o' j))]
  exact h T X anchor a d hanchor ha hd u v hu hv x y bx by' hx hy hL hz w o o'

/-- The signed grouped-lift defect of the original torus integrand is
of inverse-square size in scale-one units, including all residual
contractions. The weights use the quotient diameters of the incoming
supports and the lengths of the selected lifted lines. -/
theorem norm_taylorTreeDet_signed_defect_le_of_groupedLift
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ 0 < K ∧
      ∀ {r n : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (X : Fin (r+1) → Finset (ℝ × ℝ)) (anchor : Fin (r+1) → ℝ × ℝ)
        (a d : Fin r → ℝ × ℝ),
        (∀ i, anchor i ∈ X i) →
        (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, d j ∈ X j.succ) →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (u v : Fin n → E), (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖v i‖ ≤ 1) →
      ∀ (x y : Fin n → TaylorLiftSite) (bx by' : Fin n → Fin (r+1)),
        (∀ i, (x i).position ∈ X (bx i)) →
        (∀ i, (y i).position ∈ X (by' i)) →
      ∀ {L : ℝ}, 1 ≤ L →
      ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder),
      let p := groupedLiftPoint T L anchor a d
      let q := groupedLiftPeriod T L anchor a d
      let x' i := { x i with position := p (bx i) (x i).position }
      let y' i := { y i with position := p (by' i) (y i).position }
      let α i := q (bx i) (x i).position
      let β i := q (by' i) (y i).position
      let ε j := imageSign (q j.succ (d j) - q (firstTreeLabelledParent T j) (a j))
      let sign := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
      let D j := nearestTaylorDisplacement L (d j - a j)
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
      let S := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (d j - a j)) -
        sign * (S.det * ∏ j, shellInverseFourierInterpolation (m j) (D j))‖ ≤
        ((r : ℝ) + (n : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖) := by
  obtain ⟨C, b, K, hC, hb, _, hK, h⟩ :=
    norm_taylorTreeDet_signed_defect_le_of_groupedLift_of_decayCap P c0 hc (show (0 : ℝ) < 1 by norm_num)
  exact ⟨C, b, K, hC, hb, hK, h⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
