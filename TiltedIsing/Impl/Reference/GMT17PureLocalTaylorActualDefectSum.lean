-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDefectHistories

/-! # Finite-size defect summed over the actual compatible Wick histories

The positive comparison covariance is the symmetric shortest-displacement
envelope. The full residual determinant is compared before taking absolute
values. Each incoming support pays its diameter weight once, as in the
common-lift argument of manuscript the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] and GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The signed planar term for the scale-one lift of a fixed Wick
history. Its sign is the product of the periods of all contracted
occurrences, and its interpolation uses the original owner labels. -/
@[expose] noncomputable def taylorLiftedWickIntegrand
    (P : GMT20Parameters) (c0 ℓ : ℝ) (z : ℂ) {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (black white : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
    (x y : Fin q → TaylorLiftSite) (anchor : Fin (r+1) → ℝ × ℝ)
    (t : T.val → ℝ) : ℂ :=
  let e := firstTreeChildLineEquiv T.val T.property
  let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
  let i' j := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm (e j))
  let flip j := decide (black (i j) = j.succ)
  let a j := if flip j then (y (i' j)).position else (x (i j)).position
  let d j := if flip j then (x (i j)).position else (y (i' j)).position
  let p := groupedLiftPoint T ℓ anchor a d
  let R := groupedLiftPeriod T ℓ anchor a d
  let D j := nearestTaylorDisplacement ℓ (d j - a j)
  let x' i := { x i with position := p (black i) (x i).position }
  let y' i := { y i with position := p (white i) (y i).position }
  let α i := R (black (contractionResidualBlack h i)) (x (contractionResidualBlack h i)).position
  let β i := R (white (contractionResidualWhite h i)) (y (contractionResidualWhite h i)).position
  let ε j := imageSign (R j.succ (d j) - R (firstTreeLabelledParent T j) (a j))
  let sign := (∏ i, imageSign (α i)) * (∏ i, imageSign (β i)) * ∏ j, ε j
  let B := taylorLiftMatrix P c0 z (Matrix.of fun _ _ => 1) x' y' shellInverseFourierInterpolation
  let m j := P.taylorShellSymbol c0 z (x (i j)).chirality (x (i j)).order (y (i' j)).order
  let mask := ∏ j : Fin r, if (x (i j)).chirality = (y (i' j)).chirality then (1 : ℂ) else 0
  let g := (taylorLiftGramBound P c0)^2
  let n := q - T.val.toList.length
  ((g : ℂ)^n * mask) * (sign * ((wickResidualMatrix T.val black white B t h).det *
    ∏ j, shellInverseFourierInterpolation (m j) (if flip j then -D j else D j)))

/-- Sum the absolute defects over all compatible Wick histories of one
tuple of incoming supports. The bound has a common inverse-square
prefactor, one diameter weight per support, and a positive tree sum. -/
theorem sum_norm_taylorActualWickDefect_le_of_support
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → ∀ {r q : ℕ}
        {X : Type} [DecidableEq X] (pos : X → ℝ × ℝ)
        (B W : Fin q → X) (black white : Fin q → Fin (r+1))
        (row col : Fin q → TaylorJetSite N)
        (support : Fin (r+1) → Finset X) (anchor : Fin (r+1) → ℝ × ℝ),
      Function.Injective (fun i => (black i, B i)) →
      Function.Injective (fun i => (white i, W i)) →
      (∀ i, B i ∈ support (black i)) → (∀ i, W i ∈ support (white i)) →
      (∀ i, (scaleOneTaylorLiftSite L k (row i)).position = pos (B i)) →
      (∀ i, (scaleOneTaylorLiftSite L k (col i)).position = pos (W i)) →
      (∀ i, anchor i ∈ (support i).image pos) →
      let ℓ := L / (2 : ℝ)^k
      let C₀ := (P.normalizedTaylorJetCov c0 L N k z).submatrix
        (taylorJetEquiv N ∘ row) (taylorJetEquiv N ∘ col)
      let F (T : Finset (ForestPair (Fin (r+1)))) (h : ContractionHistory q T.toList.length) :=
        if hT : T ∈ wickSpanningTrees then
          ∫ t in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix T black white C₀ t h).det * contractionCovarianceProduct C₀ h -
              taylorLiftedWickIntegrand P c0 ℓ z ⟨T,hT⟩ black white h
                (scaleOneTaylorLiftSite L k ∘ row) (scaleOneTaylorLiftSite L k ∘ col) anchor t
        else 0
      let A := ((taylorLiftGramBound P c0)^2)^(q-r) *
        (((r : ℝ) + ((q-r : ℕ) : ℝ)^2 + 1) * (K / ℓ^2) *
          ∏ i, Real.exp (2*b * Real.sqrt (Metric.diam
            (↑((support i).image (taylorTorusPoint ℓ ∘ pos)) : Set (AddCircle ℓ × AddCircle ℓ)))))
      let env x y := ENNReal.ofReal (taylorDefectLine C b ℓ (pos x) (pos y))
      ENNReal.ofReal (∑ T ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories T.toList black white,
        ‖F T h‖) ≤ ENNReal.ofReal A *
        ∑ T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees},
          ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*env x y)
            (support (firstTreeLabelledParent T j)) (support j.succ) := by
  obtain ⟨C, b, K, hC, hb, hbcap, hK, hbound⟩ := P.norm_integral_taylorActualWickDefect_le c0 hc hcap
  refine ⟨C, b, K, hC, hb, hbcap, hK, ?_⟩
  classical
  intro L hL N hN k z hz hℓ r q X _ pos B W black white row col support anchor
    hinjB hinjW hB hW hpB hpW hanchor ℓ C₀ F A env
  let J := Matrix.of fun i j => (taylorDefectLine C b ℓ (pos (B i)) (pos (W j)) : ℂ)
  have hJ (i j) : ENNReal.ofReal ‖J i j‖ ≤ env (B i) (W j) := by
    simp only [J, Matrix.of_apply, Complex.norm_real, env, taylorDefectLine,
      Real.norm_of_nonneg (mul_nonneg hC.le (Real.exp_nonneg _)), le_refl]
  refine SiteCluster.sum_norm_taylorWickDefect_le_of_history_bounds black white J F A
    (by dsimp [A]; positivity) ?_ B W support env ?_ hinjB hinjW hB hW hJ
  · intro T hT h hh
    let S (i) := (support i).image pos
    let U : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees} := ⟨T, hT⟩
    have hcoordB (i) : (scaleOneTaylorLiftSite L k (row i)).position ∈ S (black i) :=
      hpB i ▸ Finset.mem_image_of_mem pos (hB i)
    have hcoordW (i) : (scaleOneTaylorLiftSite L k (col i)).position ∈ S (white i) :=
      hpW i ▸ Finset.mem_image_of_mem pos (hW i)
    have hh' : ContractionHistoryCompatible T.toList black white h := (Finset.mem_filter.mp hh).2
    have hraw := hbound hL hN k hz hℓ U black white h hh' row col S anchor hanchor hcoordB hcoordW
    simp only [F, dif_pos hT]
    let e := firstTreeChildLineEquiv T hT
    let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
    let flip j := decide (black (i j) = j.succ)
    have hline := taylorDefectLine_product_eq_history_norm U h C b ℓ hC.le
      (zero_lt_one.trans_le hℓ) (pos ∘ B) (pos ∘ W) flip
    dsimp only at hraw hline
    have hlen : T.toList.length = r := wickSpanningTrees_toList_length T hT
    have hdist {x y : ℝ × ℝ} (v : Bool) :
        (if v then x else y) - (if v then y else x) =
          if v then x - y else y - x := by cases v <;> rfl
    refine hraw.trans ?_
    rw [show q - U.val.toList.length = q-r from congrArg (q - ·) hlen]
    simp only [A, S, Finset.image_image, hdist, Function.comp_apply, hpB, hpW]
    simpa only [A, mul_assoc, flip, i, e, Function.comp_apply, ℓ, J] using (congrArg (fun v : ℝ => A * v) hline).le
  · intro x y
    exact congrArg ENNReal.ofReal (taylorDefectLine_comm C b ℓ (pos x) (pos y))

end TiltedIsing.Impl.Reference.GMT20Parameters
