-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefectSum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTree
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftComparison
import Mathlib.Tactic

/-! # Absolute branching estimate on the actual planar Wick histories

The residual matrix depends on the history through its common lift.
Estimate its full determinant before summing the contracted line
assignments, using the BBF method of GMT17 §6.1 (arXiv:1406.7710).
-/

public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem norm_taylorLiftedWickIntegrand_le
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {C b : ℝ} (hC : 0 ≤ C)
    (hline : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ∀ w a d (v : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a d) v‖ ≤
        C * Real.exp (-b * Real.sqrt ‖v‖))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (black white : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
    (x y : Fin q → TaylorLiftSite) (anchor : Fin (r+1) → ℝ × ℝ) (t : T.val → ℝ) :
    let J := Matrix.of fun i j => (taylorDefectLine C b ℓ (x i).position (y j).position : ℂ)
    ‖P.taylorLiftedWickIntegrand c0 ℓ z T black white h x y anchor t‖ ≤
      ((taylorLiftGramBound P c0)^2)^(q-r) * ‖contractionCovarianceProduct J h‖ := by
  classical
  intro J
  let e := firstTreeChildLineEquiv T.val T.property
  let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
  let i' j := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm (e j))
  let flip j := decide (black (i j) = j.succ)
  let a j := if flip j then (y (i' j)).position else (x (i j)).position
  let d j := if flip j then (x (i j)).position else (y (i' j)).position
  let p := groupedLiftPoint T ℓ anchor a d
  let R := groupedLiftPeriod T ℓ anchor a d
  let D j := nearestTaylorDisplacement ℓ (d j - a j)
  let X i := { x i with position := p (black i) (x i).position }
  let Y j := { y j with position := p (white j) (y j).position }
  let α i := R (black (contractionResidualBlack h i)) (x (contractionResidualBlack h i)).position
  let β i := R (white (contractionResidualWhite h i)) (y (contractionResidualWhite h i)).position
  let ε j := imageSign (R j.succ (d j) - R (firstTreeLabelledParent T j) (a j))
  let sign := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
  let mask := ∏ j : Fin r, if (x (i j)).chirality = (y (i' j)).chirality then (1 : ℂ) else 0
  let B := taylorLiftMatrix P c0 z (Matrix.of fun _ _ => 1) X Y shellInverseFourierInterpolation
  let l := contractionResidualBlack h
  let w := contractionResidualWhite h
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
    (fun e => e.1.2) T.val
  let s := forestEdgeParameters (fun e : ForestPair (Fin (r+1)) => e.1.1)
    (fun e => e.1.2) T.val
  obtain ⟨v, hv, hvnorm⟩ := forestInterpolation_exists_complex_unit_gram G (s t)
  let M := Matrix.of fun a b => ⟪v (black (l a)), v (white (w b))⟫_ℂ
  have hR : wickResidualMatrix T.val black white B t h =
      taylorLiftMatrix P c0 z M (X ∘ l) (Y ∘ w) shellInverseFourierInterpolation := by
    ext a b
    simp only [wickResidualMatrix, B, taylorLiftMatrix, Matrix.of_apply, mul_one,
      M, hv, G, s, l, w, Function.comp_apply]
    ring
  have hdet : ‖(wickResidualMatrix T.val black white B t h).det‖ ≤ 1 := by
    rw [hR]
    exact norm_taylorLiftMatrix_planar_det_le_one P c0 hc hz _ _
      (fun j => (hvnorm (black (l j))).le) (fun j => (hvnorm (white (w j))).le) _ _
  have hmask : ‖mask‖ ≤ 1 := by
    unfold mask
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro j _
    split_ifs <;> simp
  have hsign : ‖sign‖ = 1 := by
    simp [sign, ε, norm_prod, norm_imageSign]
  let m j := P.taylorShellSymbol c0 z (x (i j)).chirality (x (i j)).order (y (i' j)).order
  let Q := ∏ j, shellInverseFourierInterpolation (m j) (if flip j then -D j else D j)
  have hQ : ‖Q‖ ≤ ‖contractionCovarianceProduct J h‖ := by
    rw [← taylorDefectLine_product_eq_history_norm T h C b ℓ hC hℓ
      (fun i => (x i).position) (fun j => (y j).position) flip]
    unfold Q
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    have h := hline z hz (x (i j)).chirality (x (i j)).order (y (i' j)).order
      (if flip j then -D j else D j)
    cases hj : flip j <;> simpa only [a,d,D,hj,ite_true,ite_false,Bool.false_eq_true,norm_neg] using h
  let Γ := (taylorLiftGramBound P c0)^2
  have hG : ‖((Γ : ℂ)^(q-T.val.toList.length))*mask‖ ≤ Γ^(q-r) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
      wickSpanningTrees_toList_length _ T.property]
    exact mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _) hmask
  have hZ : ‖sign * ((wickResidualMatrix T.val black white B t h).det * Q)‖ ≤
      ‖contractionCovarianceProduct J h‖ := by
    rw [norm_mul,hsign,one_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right hdet (norm_nonneg Q)).trans (by simpa only [one_mul] using hQ)
  change ‖(((Γ : ℂ)^(q-T.val.toList.length))*mask) *
    (sign * ((wickResidualMatrix T.val black white B t h).det * Q))‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul hG hZ (norm_nonneg _) (pow_nonneg (sq_nonneg _) _)

/-- The absolute grouped planar amplitudes can carry the torus diameter
of the entire tuple with the same exponent on each input support.
The extra edge weights spend the planar shell decay. The residual Gram
cost is common to all compatible histories. -/
theorem sum_norm_taylorPlanarWick_le_supportProducts
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ {ℓ : ℝ}, 0 < ℓ → ∀ {z : ℂ}, ‖z‖ ≤ 1/2 →
      ∀ κ ∈ Set.Ico 0 b, ∀ {r q : ℕ} {X : Type} [DecidableEq X] (pos : X → ℝ × ℝ)
      (B W : Fin q → X) (black white : Fin q → Fin (r+1))
      (x y : Fin q → TaylorLiftSite)
      (support : Fin (r+1) → Finset X) (anchor : Fin (r+1) → ℝ × ℝ),
      Function.Injective (fun i => (black i, B i)) →
      Function.Injective (fun j => (white j, W j)) →
      (∀ i, B i ∈ support (black i)) → (∀ j, W j ∈ support (white j)) →
      (∀ i, (x i).position = pos (B i)) → (∀ j, (y j).position = pos (W j)) →
      let F (T : Finset (ForestPair (Fin (r+1))))
          (h : ContractionHistory q T.toList.length) :=
        if hT : T ∈ wickSpanningTrees then
          ∫ t in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1),
            P.taylorLiftedWickIntegrand c0 ℓ z ⟨T,hT⟩ black white h x y anchor t
        else 0
      let wt (S : Finset X) := Real.exp (κ * Real.sqrt (Metric.diam
        (↑(S.image (taylorTorusPoint ℓ ∘ pos)) : Set (AddCircle ℓ × AddCircle ℓ))))
      let env a d := ENNReal.ofReal (taylorDefectLine C (b-κ) ℓ (pos a) (pos d))
      ENNReal.ofReal (∑ T ∈ wickSpanningTrees,
        ∑ h ∈ compatibleContractionHistories T.toList black white,
          wt (Finset.univ.biUnion support) * ‖F T h‖) ≤
          ENNReal.ofReal (((taylorLiftGramBound P c0)^2)^(q-r) * ∏ i, wt (support i)) *
            ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
              ∏ j : Fin r, firstTreeSupportEdge (fun a d => 2*env a d)
                (support (firstTreeLabelledParent T j)) (support j.succ) := by
  classical
  obtain ⟨C,b,hC,hb,hdec⟩ := P.taylorShellSymbol_uniform_decay c0 hc
  refine ⟨C,b,hC,hb,?_⟩
  intro ℓ hℓ z hz κ hκ r q X _ pos B W black white x y support anchor
    hinjB hinjW hB hW hx hy F wt env
  let J (c : ℝ) := Matrix.of fun i j => (taylorDefectLine C c ℓ (pos (B i)) (pos (W j)) : ℂ)
  let G := (taylorLiftGramBound P c0)^2
  let M := wt (Finset.univ.biUnion support)
  let V := ∏ i, wt (support i)
  have hV : 0 ≤ V := Finset.prod_nonneg (fun i _ => Real.exp_nonneg _)
  have hM : 0 ≤ M := Real.exp_nonneg _
  have hG : 0 ≤ G := sq_nonneg _
  let F' (T : Finset (ForestPair (Fin (r+1)))) (h : ContractionHistory q T.toList.length) :=
    (M : ℂ) * F T h
  have hwgt (T : Finset (ForestPair (Fin (r+1)))) (h : ContractionHistory q T.toList.length) :
      ‖F' T h‖ = M * ‖F T h‖ := by
    rw [show F' T h = (M : ℂ) * F T h by rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg hM]
  change ENNReal.ofReal (∑ T ∈ wickSpanningTrees,
    ∑ h ∈ compatibleContractionHistories T.toList black white, M * ‖F T h‖) ≤ _
  simp_rw [← hwgt]
  refine SiteCluster.sum_norm_taylorWickDefect_le_of_history_bounds
    black white (J (b-κ)) F' (G^(q-r)*V) (mul_nonneg (pow_nonneg hG _) hV)
    ?_ B W support env ?_ hinjB hinjW hB hW ?_
  · intro T hT h hh
    rw [hwgt]
    let U : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees} := ⟨T,hT⟩
    let cube := Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1)
    let μ := volume.restrict cube
    let hμ : IsFiniteMeasure μ := ⟨by simp [μ,cube,Real.volume_Icc_pi]⟩
    have hbound t := norm_taylorLiftedWickIntegrand_le P c0 hc hC.le hdec hℓ hz
      U black white h x y anchor t
    have hJ : (Matrix.of fun i j => (taylorDefectLine C b ℓ (x i).position (y j).position : ℂ)) =
        J b := by ext i j; simp only [J,Matrix.of_apply,hx,hy]
    simp only [hJ] at hbound
    have hraw : ‖F T h‖ ≤ G^(q-r) * ‖contractionCovarianceProduct (J b) h‖ := by
      simpa [F,dite_eq_left hT,cube,μ,Measure.real,Real.volume_Icc_pi,G] using
        (norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall hbound))
    refine (mul_le_mul_of_nonneg_left hraw hM).trans ?_
    let e := firstTreeChildLineEquiv T hT
    let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
    let i' j := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm (e j))
    let flip j := decide (black (i j) = j.succ)
    let a j := if flip j then W (i' j) else B (i j)
    let d j := if flip j then B (i j) else W (i' j)
    have hmem (j : Fin r) : a j ∈ support (firstTreeLabelledParent U j) ∧
        d j ∈ support j.succ := by
      rcases taylorSelectedLine_owner U black white h ((Finset.mem_filter.mp hh).2) j with
        ⟨hbj,hwj⟩ | ⟨hbj,hwj⟩
      · change black (i j) = j.succ at hbj
        change white (i' j) = firstTreeLabelledParent U j at hwj
        have hj : flip j = true := decide_eq_true hbj
        simpa only [a,d,hj,ite_true,← hbj,← hwj] using And.intro (hW (i' j)) (hB (i j))
      · change black (i j) = firstTreeLabelledParent U j at hbj
        change white (i' j) = j.succ at hwj
        have hj : flip j = false :=
          decide_eq_false (fun he => (firstTreeLabelledParent_spec U j).1.ne (he.symm.trans hbj))
        simpa only [a,d,hj,Bool.false_eq_true,ite_false,← hbj,← hwj] using
          And.intro (hB (i j)) (hW (i' j))
    let Xp := taylorTorusPoint ℓ ∘ pos
    let distLine j := dist (Xp (a j)) (Xp (d j))
    have hglue : M ≤ V * ∏ j, Real.exp (κ * Real.sqrt (distLine j)) := by
      have h := SiteCluster.labelledTree_diameterWeight_le κ 1 hκ.1 zero_le_one U
        (fun i => (support i).image Xp) (Xp ∘ a) (Xp ∘ d)
        (fun j => Finset.mem_image_of_mem _ (hmem j).1)
        (fun j => Finset.mem_image_of_mem _ (hmem j).2)
      simpa only [M,V,wt,← Finset.biUnion_image,one_mul,Function.comp_apply,distLine,Xp] using h
    have hp (c : ℝ) :
        ‖contractionCovarianceProduct (J c) h‖ =
          ∏ j, C * Real.exp (-c * Real.sqrt (distLine j)) := by
      have hh := (taylorDefectLine_product_eq_history_norm U h C c ℓ hC.le hℓ
        (pos ∘ B) (pos ∘ W) flip).symm
      dsimp only at hh
      rw [show ‖contractionCovarianceProduct (J c) h‖ = _ from hh]
      apply Finset.prod_congr rfl
      intro j _
      simp only [distLine,Xp,Function.comp_apply]
      rw [norm_nearestTaylorDisplacement hℓ, dist_taylorTorusPoint hℓ]
      cases hj : flip j <;>
        simp only [a,d,i,i',e,U,hj,Bool.false_eq_true,ite_false,ite_true]
    rw [hp b,hp (b-κ)]
    calc
      M * (G^(q-r) * ∏ j, C * Real.exp (-b * Real.sqrt (distLine j))) ≤
          (V * ∏ j, Real.exp (κ * Real.sqrt (distLine j))) *
            (G^(q-r) * ∏ j, C * Real.exp (-b * Real.sqrt (distLine j))) := by
        exact mul_le_mul_of_nonneg_right hglue (by positivity)
      _ = G^(q-r) * V * ∏ j, C * Real.exp (-(b-κ) * Real.sqrt (distLine j)) := by
        have heq : (∏ j : Fin r, C * Real.exp (-(b-κ) * Real.sqrt (distLine j))) =
            ∏ j : Fin r, Real.exp (κ * Real.sqrt (distLine j)) *
              (C * Real.exp (-b * Real.sqrt (distLine j))) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [mul_left_comm (Real.exp (κ * Real.sqrt (distLine j))) C, ← Real.exp_add]
          congr 2
          ring
        simp only [heq,Finset.prod_mul_distrib]
        ac_rfl
  · intro a d
    exact congrArg ENNReal.ofReal (taylorDefectLine_comm C (b-κ) ℓ (pos a) (pos d))
  · intro i j
    change ENNReal.ofReal ‖(taylorDefectLine C (b-κ) ℓ (pos (B i)) (pos (W j)) : ℂ)‖ ≤ _
    have hnonneg : 0 ≤ taylorDefectLine C (b-κ) ℓ (pos (B i)) (pos (W j)) :=
      mul_nonneg hC.le (Real.exp_nonneg _)
    rw [Complex.norm_real,Real.norm_of_nonneg hnonneg]

end TiltedIsing.Impl.Reference.GMT20Parameters
