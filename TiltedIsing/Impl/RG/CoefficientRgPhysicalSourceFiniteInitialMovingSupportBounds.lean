-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingExternalBudgets

/-! # Moving ultraviolet coefficients bounded by support trees

Both choices of root retain the original finite physical sites
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal InnerProductSpace

/-- Apply the finite BBF support estimate to the original moving
cumulant. The external costs come from its actual moving rows. The
Gram factors enter jointly across all selected inputs. -/
theorem torusFirstTrees_movingSiteTuple_le_of_gram
    {r d : ℕ} {n t : Fin (r+1) → ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : RGTorusShape) (a b : Fin (r+1) → ℝ) (P : Fin (r+1) → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hn : ∀ v, n v = (P v).val.card)
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (s ε : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (coef : Fin (r+1) → ℂ) (u v : FirstTreePatchLabel n → H) :
    let Γ := rgPeriodLattice T.basis
    let ST i := torusEntropyPatches_quotientPatchSupport T (a i) (b i) (P i) (S i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := torusFirstTreesMovingPatchCovariance ST y fast
    let support i := rgTorusPatternSupport (P i)
    let q := 2*s + ε
    let g := torusFirstTreesMovingPhysicalFastRow T y fast
    let k := torusFirstTreesStencilEdge Γ (2*s) g
    let cost (x : FirstTreePatchLabel n) (j : Fin (2*d)) :=
      torusFirstTreesQuotientEdgeCost Γ (torusFirstTreesSelectedSite Γ S x).1 (out j).1
    let ext (x : FirstTreePatchLabel n) := (if x.2 then rW else rB) * (Real.exp q *
      firstStepTorusWeightedNorm (torusFirstStepModePeriodLattice T) q
        (torusFirstTreesMovingPatchExternalRow ST K y slow x))
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let f j := ext (label j) + if (label j).2 then max 1 ‖u (label j)‖ else max 1 ‖v (label j)‖
    let z i := coef i * ((P i).val.toList.map (rgBerezinEdgeCoefficient T w y)).prod
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y fast)
        (fun i => torusFirstTreesMovingSiteInput w y slow rB rW out (P i) (coef i)))‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge (fun x z => 2 * k x z)
        (support (firstTreeLabelledParent F j)) (support j.succ)
    let A := ENNReal.ofReal (∏ i, ‖z i / (K i).det‖)
    let B := (∏ j, f j) * Real.exp (2*s*(3*∑ i, ((support i).card : ℝ)))
    (∀ i, coef i ≠ 0 → (K i).det ≠ 0) →
    (∀ x z : FirstTreePatchLabel n, x.2 = true → z.2 = false →
      torusFirstTreesSelectedCovariance K C ((firstTreePatchEnum n).symm x.1)
        ((firstTreePatchEnum n).symm z.1) = ⟪u x, v z⟫_ℂ) →
    (∑ U, ENNReal.ofReal (wt U)) ≤ A * (ENNReal.ofReal B * trees) ∧
    ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
      A * (ENNReal.ofReal (B * ∑ j, Real.exp (-ε * cost (label j) root)) * trees) := by
  intro Γ ST K C support q g k cost ext label f z wt trees A B hdet hgram
  let e := torusFirstTreesMovingPatchExternalVector ST y slow rB rW out
  have hword i := torusFirstTrees_patternWord_perm_patch T (a i) (b i) (P i) (S i)
    (hn i) (hB i) (hW i)
  have hnorm U := torusFirstTrees_movingSiteCumulant_norm_eq_patch
    w y fast slow rB rW out P ST (fun i => hword i) coef hdet U
  have hdet' i (hi : z i ≠ 0) : (K i).det ≠ 0 := hdet i (left_ne_zero_of_mul hi)
  have hS i := torusFirstTrees_physicalPatchSupport T (a i) (b i) (P i) (S i) (hB i) (hW i)
  have hb x := torusFirstTrees_movingExternal_markedBudgets T a b P S hB hW w y slow
    rB rW hrB hrW out s ε hs hε x
  have hcov (x z : FirstTreePatchLabel n) (hx : x.2 = true) (hz : z.2 = false) :
      ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K C
        ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm z.1)‖ *
        Real.exp (2*s * torusFirstTreesQuotientEdgeCost Γ
          (torusFirstTreesSelectedSite Γ S x).1 (torusFirstTreesSelectedSite Γ S z).1)) ≤
        k (torusFirstTreesSelectedSite Γ S x) (torusFirstTreesSelectedSite Γ S z) := by
    have hx' := torusFirstTrees_movingSelectedSite_eq T a b P S hB hW x
    have hz' := torusFirstTrees_movingSelectedSite_eq T a b P S hB hW z
    simp only [hx, ite_true] at hx'
    simp only [hz, Bool.false_eq_true, ite_false] at hz'
    rw [hx', hz']
    exact torusFirstTrees_movingSelectedCovariance_le_stencil ST w y hy fast (2*s) x.1 z.1
  have hsupp i := (P i).2.2.2
  have hk := torusFirstTrees_stencilEdge_comm Γ (2*s) g
  constructor
  · have h := torusFirstTrees_selectedCumulant_sourceInput_le_of_budgets Γ S support
      (fun i => (hS i).1) (fun i => (hS i).2) hsupp K C z e hdet' u v k hk
      out marks hmarks s hs ext (fun x => (hb x).1) hgram hcov (fun x => (hb x).2.1)
    dsimp only [wt]
    simp_rw [hnorm]
    exact h
  · intro root
    let profile x := Real.exp (-ε * cost x root)
    have h := torusFirstTrees_selectedCumulant_output_le_with_source_marks_of_budgets Γ S support
      (fun i => (hS i).1) (fun i => (hS i).2) hsupp K C z e hdet' u v k hk
      out root marks hmarks s hs ext profile (fun x => (hb x).1)
      (fun _ => (Real.exp_pos _).le) hgram hcov (fun x => (hb x).2.2 root) (fun x => (hb x).2.1)
    dsimp only [wt]
    simp_rw [hnorm]
    exact h

end TiltedIsing.Impl.RG
