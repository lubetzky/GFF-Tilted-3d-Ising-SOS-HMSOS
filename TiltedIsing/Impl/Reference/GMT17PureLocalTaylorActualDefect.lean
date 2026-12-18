-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorIntegratedDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSelectedLines

/-! # The grouped defect for actual BBF contractions

The signed finite-size estimate applies to the Wick covariance
submatrix of the sampled Taylor generators, in the scale-one units
of manuscript the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] and GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem wickResidual_det_smul {V : Type*} [LinearOrder V] {q : ℕ}
    (T : Finset (ForestPair V)) (b w : Fin q → V)
    (A : Matrix (Fin q) (Fin q) ℂ) (g : ℂ) (s : T → ℝ)
    (h : ContractionHistory q T.toList.length) :
    (wickResidualMatrix T b w (g • A) s h).det =
      g^(q - T.toList.length) * (wickResidualMatrix T b w A s h).det := by
  rw [show wickResidualMatrix T b w (g • A) s h = g • wickResidualMatrix T b w A s h by
    ext i j
    simp only [wickResidualMatrix, Matrix.smul_apply, smul_eq_mul]
    ac_rfl, Matrix.det_smul, Fintype.card_fin]

/-- The actual torus integrand differs from its planar grouped lift by
the common chirality mask and the residual Gram normalization times
the grouped signed defect. The exponent uses precisely the number of
unselected black (or white) occurrences. -/
theorem integral_taylorActualWickDefect_eq_normalized
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (b w : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
    (row col : Fin q → TaylorJetSite N) (planar : (T.val → ℝ) → ℂ) :
    let C := (P.normalizedTaylorJetCov c0 L N k z).submatrix
      (taylorJetEquiv N ∘ row) (taylorJetEquiv N ∘ col)
    let ℓ := L / 2^k
    let X := scaleOneTaylorLiftSite L k ∘ row
    let Y := scaleOneTaylorLiftSite L k ∘ col
    let A := taylorLiftMatrix P c0 z (Matrix.of fun _ _ => 1) X Y (torusProbeKernel c0 ℓ)
    let e := firstTreeChildLineEquiv T.val T.property
    let i j := (contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm (e j))
    let i' j := (contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm (e j))
    let μ := ∏ j : Fin r, if (X (i j)).chirality = (Y (i' j)).chirality then (1 : ℂ) else 0
    let g := (((taylorLiftGramBound P c0)^2 : ℝ) : ℂ)^(q - T.val.toList.length)
    let line (j : Fin r) := torusProbeKernel c0 ℓ
      (P.taylorShellSymbol c0 z (X (i j)).chirality (X (i j)).order (Y (i' j)).order)
      ((Y (i' j)).position - (X (i j)).position)
    let cube := Set.Icc (fun _ : T.val => (0 : ℝ)) (fun _ => 1)
    (∫ s in cube, (wickResidualMatrix T.val b w C s h).det *
        contractionCovarianceProduct C h - (g * μ) * planar s) =
      (g * μ) * ∫ s in cube, (wickResidualMatrix T.val b w A s h).det *
        (∏ j, line j) - planar s := by
  classical
  intro C ℓ X Y A e i i' μ g line cube
  have hC : C = (((taylorLiftGramBound P c0)^2 : ℝ) : ℂ) • A :=
    P.normalizedTaylorJetCov_submatrix_eq_scaleOneLift c0 hc hL hN k z row col
  have hprod : contractionCovarianceProduct C h = μ * ∏ j, line j := by
    rw [P.taylorSelectedCovarianceProduct_eq_scaleOne c0 hc hL hN k z T h row col]
    unfold μ
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    change (if (X (i j)).chirality = (Y (i' j)).chirality then line j else 0) = _
    split_ifs <;> simp only [one_mul, zero_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [hprod, hC, wickResidual_det_smul]
  change (g * _)* (μ * _) - (g * μ) * _ = (g * μ) * (_ * _ - _)
  ring

/-- The actual scale-one BBF defect on the selected history has the
grouped support envelope. The planar term uses the original contracted
chiralities and the identical Wick interpolation parameters. -/
theorem norm_integral_taylorActualWickDefect_le
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {cap : ℝ} (hcap : 0 < cap) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ b ≤ cap ∧ 0 < K ∧
      ∀ {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → ∀ {r q : ℕ}
        (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
        (black white : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length),
        ContractionHistoryCompatible T.val.toList black white h →
      ∀ (row col : Fin q → TaylorJetSite N)
        (S : Fin (r+1) → Finset (ℝ × ℝ)) (anchor : Fin (r+1) → ℝ × ℝ),
        (∀ i, anchor i ∈ S i) →
        (∀ i, (scaleOneTaylorLiftSite L k (row i)).position ∈ S (black i)) →
        (∀ i, (scaleOneTaylorLiftSite L k (col i)).position ∈ S (white i)) →
      let ℓ := L / (2 : ℝ)^k
      let x := scaleOneTaylorLiftSite L k ∘ row
      let y := scaleOneTaylorLiftSite L k ∘ col
      let C₀ := (P.normalizedTaylorJetCov c0 L N k z).submatrix
        (taylorJetEquiv N ∘ row) (taylorJetEquiv N ∘ col)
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
      let cube := Set.Icc (fun _ : T.val => (0 : ℝ)) (fun _ => 1)
      ‖∫ t in cube, (wickResidualMatrix T.val black white C₀ t h).det *
          contractionCovarianceProduct C₀ h -
        ((g : ℂ)^n * mask) * (sign * ((wickResidualMatrix T.val black white B t h).det *
          ∏ j, shellInverseFourierInterpolation (m j) (if flip j then -D j else D j)))‖ ≤
        g^n * (((r : ℝ) + (n : ℝ)^2 + 1) * (K / ℓ^2) *
          (∏ i, Real.exp (2*b * Real.sqrt
            (Metric.diam (↑((S i).image (taylorTorusPoint ℓ)) : Set (AddCircle ℓ × AddCircle ℓ))))) *
          ∏ j, C * Real.exp (-b * Real.sqrt ‖D j‖)) := by
  obtain ⟨C, b, K, hC, hb, hbcap, hK, hbound⟩ :=
    P.norm_integral_wickResidual_signed_defect_le_of_groupedLift_of_decayCap c0 hc hcap
  refine ⟨C, b, K, hC, hb, hbcap, hK, ?_⟩
  classical
  intro L hL N hN k z hz hℓ r q T black white h hh row col S anchor hanchor hx hy
  intro ℓ x y C₀ e i i' flip a d p R D x' y' α β ε sign B m mask g n cube
  change ∀ i, (x i).position ∈ S (black i) at hx
  change ∀ i, (y i).position ∈ S (white i) at hy
  have hmem (j : Fin r) :
      a j ∈ S (firstTreeLabelledParent T j) ∧ d j ∈ S j.succ := by
    rcases taylorSelectedLine_owner T black white h hh j with ⟨hbj, hwj⟩ | ⟨hbj, hwj⟩
    · change black (i j) = j.succ at hbj
      change white (i' j) = firstTreeLabelledParent T j at hwj
      have hflip : flip j = true := decide_eq_true hbj
      simpa only [a, d, hflip, ite_true, ← hwj, ← hbj] using And.intro (hy (i' j)) (hx (i j))
    · change black (i j) = firstTreeLabelledParent T j at hbj
      change white (i' j) = j.succ at hwj
      have hne := (firstTreeLabelledParent_spec T j).1.ne
      have hflip : flip j = false := decide_eq_false (fun he => hne (he.symm.trans hbj))
      simpa only [a, d, hflip, Bool.false_eq_true, ite_false, ← hbj, ← hwj] using
        And.intro (hx (i j)) (hy (i' j))
  have hd (j : Fin r) :
      (y (i' j)).position - (x (i j)).position =
        if flip j then -(d j - a j) else d j - a j := by
    cases hj : flip j <;> simp only [a, d, hj, Bool.false_eq_true, ite_false, ite_true, neg_sub]
  have hNorm : ‖mask‖ ≤ 1 := by
    rw [show ‖mask‖ = ∏ j : Fin r,
      ‖if (x (i j)).chirality = (y (i' j)).chirality then (1 : ℂ) else 0‖ from norm_prod _ _]
    apply Finset.prod_le_one₀
    · exact fun _ _ => norm_nonneg _
    · intro j _
      split_ifs <;> simp
  let F (t : T.val → ℝ) := sign * ((wickResidualMatrix T.val black white B t h).det *
    ∏ j, shellInverseFourierInterpolation (m j) (if flip j then -D j else D j))
  have hEq := P.integral_taylorActualWickDefect_eq_normalized c0 hc hL hN k z
    T black white h row col F
  dsimp only at hEq
  change (∫ t in cube, _ - ((g : ℂ)^n * mask) * F t) = _ at hEq
  rw [hEq, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul
    (mul_le_of_le_one_right (by positivity) hNorm) ?_ (norm_nonneg _) (by positivity)
  have hbnd := hbound T S anchor a d hanchor (fun j => (hmem j).1) (fun j => (hmem j).2)
    black white h x y hx hy hℓ hz (fun j => (x (i j)).chirality)
    (fun j => (x (i j)).order) (fun j => (y (i' j)).order) flip
  dsimp only at hbnd
  simpa only [← hd] using hbnd

end TiltedIsing.Impl.Reference.GMT20Parameters
