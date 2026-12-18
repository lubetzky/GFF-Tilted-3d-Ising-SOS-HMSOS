-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorGroupedLift
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTreeLimit
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope

/-! # Finite-size comparison on the common BBF lift

The short-lift estimate differentiates the whole product. On a long
lift the determinant remains bounded, and the product of block and
line reserves pays the inverse square of the side length.
-/

public section

open scoped InnerProductSpace
open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The unit Gram determinant bound passes from the torus to the
plane at fixed positions. -/
theorem norm_taylorLiftMatrix_planar_det_le_one (P : GMT20Parameters) (c0 : ℝ)
    (hc : 0 < c0) {z : ℂ} (hz : ‖z‖ ≤ 1/2) {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : Fin n → E) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1)
    (x y : Fin n → TaylorLiftSite) :
    ‖(taylorLiftMatrix P c0 z (Matrix.of fun i j => ⟪u i, v j⟫_ℂ)
      x y shellInverseFourierInterpolation).det‖ ≤ 1 := by
  let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
  have h := tendsto_taylorTreeDet_of_ratio_tendsto P c0 hc B x y
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
    (z := fun _ => z) tendsto_const_nhds (Eventually.of_forall fun _ => hz) hz
    (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (d := fun _ i => i.elim0) (d₀ := fun i => i.elim0) (fun i => i.elim0)
  have hd : Tendsto (fun L => (taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)).det)
      atTop (𝓝 (taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation).det) := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h
  apply le_of_tendsto hd.norm
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact norm_taylorLiftMatrix_torus_det_le_one P c0 hc hL hz u v hu hv x y

/-- The same grouped-lift estimate with the decay exponent bounded by an incoming reserve. -/
theorem norm_taylorTreeDet_sub_le_of_grouped_lift_of_decayCap
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {r n : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (X : Fin (r+1) → Finset (ℝ × ℝ)) (a d : Fin r → ℝ × ℝ),
        (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, d j ∈ X j.succ) →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (u v : Fin n → E), (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖v i‖ ≤ 1) →
      ∀ (x y : Fin n → TaylorLiftSite),
        (∀ i, (x i).position ∈ Finset.univ.biUnion X) →
        (∀ i, (y i).position ∈ Finset.univ.biUnion X) →
      ∀ {L : ℝ}, 1 ≤ L → (∀ j, ‖d j - a j‖ ≤ L/2) →
      ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder),
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
      let D := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (d j - a j)) -
        D.det * (∏ j, shellInverseFourierInterpolation (m j) (d j - a j))‖ ≤
        ((r : ℝ) + (n : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (b * Real.sqrt (Metric.diam (↑(X i) : Set (ℝ × ℝ))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖d j - a j‖) := by
  classical
  obtain ⟨C₁, b₁, K₁, hC₁, hb₁, hK₁, hshort⟩ := norm_taylorShortLift_treeDet_sub_le P c0 hc
  obtain ⟨C₂, b₂, hC₂, hb₂, hline⟩ := taylorShortLine_common_bound P c0 hc
  let b := min (min b₁ b₂ / 2) cap
  have hb : 0 < b := lt_min (half_pos (lt_min hb₁ hb₂)) hcap
  obtain ⟨K₂, hK₂, hlong⟩ := SiteCluster.labelledTree_longLift_inverseSquare_reserve
    (E := ℝ × ℝ) hb
  let C := max C₁ C₂
  refine ⟨C, b, K₁ + 2*K₂, hC₁.trans_le (le_max_left _ _), hb, min_le_right _ _, by positivity, ?_⟩
  intro r n T X a d ha hd E _ _ u v hu hv x y hx hy L hL hlineLen z hz w o o'
  dsimp only
  let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
  let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
  let D := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
  let m j := P.taylorShellSymbol c0 z (w j) (o j) (o' j)
  let W := ∏ i, Real.exp (b * Real.sqrt (Metric.diam (↑(X i) : Set (ℝ × ℝ))))
  let f j := C * Real.exp (-b * Real.sqrt ‖d j - a j‖)
  let e j := Real.exp (b * Real.sqrt ‖d j - a j‖)
  have hW : 1 ≤ W := Finset.one_le_prod₀ fun _ _ =>
    Real.one_le_exp_iff.mpr (by positivity)
  have hf j : 0 ≤ f j := mul_nonneg (hC₁.le.trans (le_max_left _ _)) (Real.exp_nonneg _)
  have h₁ j : C₁ * Real.exp (-b₁ * Real.sqrt ‖d j - a j‖) ≤ f j := by
    apply mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) (by positivity)
    have hb' : b ≤ b₁ := (min_le_left _ _).trans ((half_le_self (le_min hb₁.le hb₂.le)).trans (min_le_left _ _))
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb') (Real.sqrt_nonneg _)
  have h₂ j : C₂ * Real.exp (-b₂ * Real.sqrt ‖d j - a j‖) * e j ≤ f j := by
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr _) (Real.exp_nonneg _) (by positivity)
    have hb' : 2*b ≤ b₂ := by
      have hmin : b ≤ min b₁ b₂ / 2 := min_le_left _ _
      linarith [min_le_right b₁ b₂]
    nlinarith [mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg ‖d j - a j‖)]
  change ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (d j - a j)) -
      D.det * (∏ j, shellInverseFourierInterpolation (m j) (d j - a j))‖ ≤
      ((r : ℝ) + (n : ℝ)^2 + 1) * ((K₁ + 2*K₂) / L^2) * W * ∏ j, f j
  by_cases hs : ∀ i j, ‖(y j).position - (x i).position‖ ≤ L/2
  · have h := hshort u v hu hv x y hL hs hz w o o' (fun j => d j - a j) hlineLen
    simp only [Fintype.card_fin] at h
    refine h.trans ?_
    calc
      _ ≤ ((r : ℝ) + (n : ℝ)^2 + 1) * ((K₁ + 2*K₂) / L^2) * 1 * ∏ j, f j := by
        rw [mul_one]
        apply mul_le_mul
        · exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
            (div_le_div_of_nonneg_right (by linarith) (sq_nonneg L))
            (by positivity) (by positivity)
        · exact Finset.prod_le_prod₀
            (fun j _ => mul_nonneg hC₁.le (Real.exp_nonneg _)) (fun j _ => h₁ j)
        · exact Finset.prod_nonneg (fun j _ => mul_nonneg hC₁.le (Real.exp_nonneg _))
        · positivity
      _ ≤ _ := by gcongr
  · push Not at hs
    obtain ⟨i, j, hij⟩ := hs
    have hL' := zero_lt_one.trans_le hL
    have hreserve := hlong T X a d ha hd hL' (x i).position (y j).position (hx i) (hy j)
      (by rw [dist_comm, dist_eq_norm]; exact hij.le)
    have hreserve' : 1 ≤ (K₂ / L^2) * (W * ∏ j, e j) := by
      simpa only [W, e, dist_eq_norm, norm_sub_rev] using hreserve
    let M j := C₂ * Real.exp (-b₂ * Real.sqrt ‖d j - a j‖)
    have hM j : 0 ≤ M j := mul_nonneg hC₂.le (Real.exp_nonneg _)
    have hT j : ‖torusProbeKernel c0 L (m j) (d j - a j)‖ ≤ M j :=
      (hline hL hz (w j) (o j) (o' j) _ (hlineLen j)).1
    have hP j : ‖shellInverseFourierInterpolation (m j) (d j - a j)‖ ≤ M j :=
      (hline hL hz (w j) (o j) (o' j) _ (hlineLen j)).2.1
    have hA := norm_taylorLiftMatrix_torus_det_le_one P c0 hc hL' hz u v hu hv x y
    have hD := norm_taylorLiftMatrix_planar_det_le_one P c0 hc hz u v hu hv x y
    calc
      _ ≤ 2 * ∏ j, M j := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_prod, norm_prod, two_mul]
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right hA (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans
            (by rw [one_mul]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hT i))
        · exact (mul_le_mul_of_nonneg_right hD (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans
            (by rw [one_mul]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hP i))
      _ ≤ (2 * ∏ j, M j) * ((K₂ / L^2) * (W * ∏ j, e j)) :=
        le_mul_of_one_le_right (by positivity) hreserve'
      _ = (2*K₂ / L^2) * W * ∏ j, (M j * e j) := by
        rw [show (∏ j, (M j * e j)) = (∏ j, M j) * (∏ j, e j) from Finset.prod_mul_distrib]
        ring
      _ ≤ ((r : ℝ) + (n : ℝ)^2 + 1) * ((K₁ + 2*K₂) / L^2) * W * ∏ j, f j := by
        have hscalar : 2*K₂ / L^2 ≤ ((r : ℝ) + (n : ℝ)^2 + 1) * ((K₁ + 2*K₂) / L^2) := by
          calc
            _ ≤ (K₁ + 2*K₂) / L^2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)
            _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity))
        refine mul_le_mul (mul_le_mul_of_nonneg_right hscalar (le_trans zero_le_one hW))
          (Finset.prod_le_prod₀ (fun j _ => mul_nonneg (hM j) (Real.exp_nonneg _)) (fun j _ => h₂ j))
          (Finset.prod_nonneg fun j _ => mul_nonneg (hM j) (Real.exp_nonneg _)) ?_
        exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (le_trans zero_le_one hW)

/-- Both lift regimes satisfy an inverse-square comparison. The cost of
a long lift uses each incoming diameter once. The displayed constant
and decay rate can be fixed for all orders and block counts. -/
theorem norm_taylorTreeDet_sub_le_of_grouped_lift
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ 0 < K ∧
      ∀ {r n : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (X : Fin (r+1) → Finset (ℝ × ℝ)) (a d : Fin r → ℝ × ℝ),
        (∀ j, a j ∈ X (firstTreeLabelledParent T j)) → (∀ j, d j ∈ X j.succ) →
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (u v : Fin n → E), (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖v i‖ ≤ 1) →
      ∀ (x y : Fin n → TaylorLiftSite),
        (∀ i, (x i).position ∈ Finset.univ.biUnion X) →
        (∀ i, (y i).position ∈ Finset.univ.biUnion X) →
      ∀ {L : ℝ}, 1 ≤ L → (∀ j, ‖d j - a j‖ ≤ L/2) →
      ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder),
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let A := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
      let D := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (d j - a j)) -
        D.det * (∏ j, shellInverseFourierInterpolation (m j) (d j - a j))‖ ≤
        ((r : ℝ) + (n : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (b * Real.sqrt (Metric.diam (↑(X i) : Set (ℝ × ℝ))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖d j - a j‖) := by
  obtain ⟨C, b, K, hC, hb, _, hK, h⟩ :=
    norm_taylorTreeDet_sub_le_of_grouped_lift_of_decayCap P c0 hc (show (0 : ℝ) < 1 by norm_num)
  exact ⟨C, b, K, hC, hb, hK, h⟩

/-- The same grouped-lift estimate with the decay exponent bounded by an incoming reserve. -/
theorem norm_taylorTreeDet_sub_le_on_groupedLift_of_decayCap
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
      let x' i := { x i with position := p (bx i) (x i).position }
      let y' i := { y i with position := p (by' i) (y i).position }
      let D j := nearestTaylorDisplacement L (d j - a j)
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let A := taylorLiftMatrix P c0 z B x' y' (torusProbeKernel c0 L)
      let S := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (D j)) -
        S.det * (∏ j, shellInverseFourierInterpolation (m j) (D j))‖ ≤
        ((r : ℝ) + (n : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖) := by
  classical
  obtain ⟨C, b, K, hC, hb, hbcap, hK, h⟩ := norm_taylorTreeDet_sub_le_of_grouped_lift_of_decayCap P c0 hc hcap
  refine ⟨C, b, K, hC, hb, hbcap, hK, ?_⟩
  intro r n T X anchor a d hanchor ha hd E _ _ u v hu hv x y bx by' hx hy L hL z hz w o o'
  dsimp only
  let p := groupedLiftPoint T L anchor a d
  let X' (i : Fin (r+1)) := (X i).image (p i)
  have hL' := zero_lt_one.trans_le hL
  have hp (j : Fin r) :
      p j.succ (d j) - p (firstTreeLabelledParent T j) (a j) =
        nearestTaylorDisplacement L (d j - a j) := groupedLiftPoint_edge T L anchor a d j
  have hs := h T X' (fun j => p (firstTreeLabelledParent T j) (a j))
    (fun j => p j.succ (d j)) (fun j => Finset.mem_image_of_mem _ (ha j))
    (fun j => Finset.mem_image_of_mem _ (hd j)) u v hu hv
    (fun i => { x i with position := p (bx i) (x i).position })
    (fun i => { y i with position := p (by' i) (y i).position })
    (fun i => Finset.mem_biUnion.mpr ⟨bx i, Finset.mem_univ _, Finset.mem_image_of_mem _ (hx i)⟩)
    (fun i => Finset.mem_biUnion.mpr ⟨by' i, Finset.mem_univ _, Finset.mem_image_of_mem _ (hy i)⟩)
    hL (norm_groupedLiftPoint_edge_le_half T L anchor a d hL') hz w o o'
  simp only [hp] at hs
  refine hs.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ =>
    mul_nonneg hC.le (Real.exp_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro i _
  have hm := diam_groupedLiftPoint_image_le T L anchor a d hL' i (X i) (hanchor i)
  apply Real.exp_le_exp.mpr
  rw [mul_comm (2 : ℝ) b, mul_assoc b]
  apply mul_le_mul_of_nonneg_left _ hb.le
  refine (Real.sqrt_le_sqrt hm).trans ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)

/-- On the lift constructed from the incoming supports and the actual
selected contractions, the entire shell-product defect is bounded by
inverse-square size times a decaying line product. The support reserve
is expressed in the original quotient diameter norm. -/
theorem norm_taylorTreeDet_sub_le_on_groupedLift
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
      let x' i := { x i with position := p (bx i) (x i).position }
      let y' i := { y i with position := p (by' i) (y i).position }
      let D j := nearestTaylorDisplacement L (d j - a j)
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let A := taylorLiftMatrix P c0 z B x' y' (torusProbeKernel c0 L)
      let S := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖A.det * (∏ j, torusProbeKernel c0 L (m j) (D j)) -
        S.det * (∏ j, shellInverseFourierInterpolation (m j) (D j))‖ ≤
        ((r : ℝ) + (n : ℝ)^2 + 1) * (K / L^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((X i).image (taylorTorusPoint L)) : Set (AddCircle L × AddCircle L))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖) := by
  obtain ⟨C, b, K, hC, hb, _, hK, h⟩ :=
    norm_taylorTreeDet_sub_le_on_groupedLift_of_decayCap P c0 hc (show (0 : ℝ) < 1 by norm_num)
  exact ⟨C, b, K, hC, hb, hK, h⟩

/-- Compare a whole planar Wick product across one spatial cell. The
selected lines use their common line envelopes, and the residual
block contributes only the square of its size to the cell error. -/
theorem norm_taylorTreeDet_planar_sub_le_of_positionChange
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {r n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (a b : Fin n → E), (∀ i, ‖a i‖ ≤ 1) → (∀ j, ‖b j‖ ≤ 1) →
      ∀ (x y : Fin n → TaylorLiftSite) (u v : Fin n → ℝ × ℝ) {δ : ℝ},
      0 ≤ δ → (∀ i, ‖u i - (x i).position‖ ≤ δ) →
      (∀ j, ‖v j - (y j).position‖ ≤ δ) →
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ (w : Fin r → ℤˣ) (o o' : Fin r → TaylorJetOrder)
        (D D' : Fin r → ℝ × ℝ) (A : Fin r → ℝ),
      let B := Matrix.of fun i j => ⟪a i, b j⟫_ℂ
      let x' i := {x i with position := u i}
      let y' i := {y i with position := v i}
      let M := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
      let M' := taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation
      let line i := shellInverseFourierInterpolation (P.taylorShellSymbol c0 z (w i) (o i) (o' i))
      (∀ i, ‖line i (D i)‖ ≤ A i ∧ ‖line i (D' i)‖ ≤ A i ∧
        ‖line i (D' i) - line i (D i)‖ ≤ δ * A i) →
      ‖M'.det * (∏ i, line i (D' i)) - M.det * (∏ i, line i (D i))‖ ≤
        ((r : ℝ) + (n : ℝ)^2) * (K*δ) * ∏ i, A i := by
  obtain ⟨K,hK,hmove⟩ := norm_taylorLift_planar_det_sub_le_of_positionChange P c0 hc
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro r n E _ _ a b ha hb x y u v δ hδ hu hv z hz w o o' D D' A B x' y' M M' line hl
  have hδK : δ ≤ max 1 K * δ := le_mul_of_one_le_left hδ (le_max_left _ _)
  have hKδ : K * δ ≤ max 1 K * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ
  have hA (i : Fin r) : 0 ≤ A i := (norm_nonneg _).trans (hl i).1
  simpa only [Fintype.card_fin] using
    finiteVolumeBBF_treeDet_sub_le (fun i => line i (D' i)) (fun i => line i (D i)) A M M'
      (max 1 K * δ) (hδ.trans hδK) (fun i => (hl i).2.1) (fun i => (hl i).1)
      (fun i => (hl i).2.2.trans (mul_le_mul_of_nonneg_right hδK (hA i)))
      (norm_taylorLiftMatrix_planar_det_le_one P c0 hc hz a b ha hb x y)
      ((hmove a b ha hb x y u v hδ hu hv z hz).trans
        (mul_le_mul_of_nonneg_left hKδ (sq_nonneg _)))

end TiltedIsing.Impl.Reference.GMT20Parameters
