-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTupleBound
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedSiteTuples

/-! # Thin and fat chart choices in the original moving tuple -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- The moving physical connected coefficient with summed scalars is
bounded by the tree with the sum of the two chart activities. Each
choice keeps the same original support and all physical source marks. -/
theorem torusFirstTrees_movingSiteTuple_split_le_of_class
    {r d : ℕ} (T : RGTorusShape) (P : Fin (r+1) → RGTorusPattern T)
    (ch : Bool → ∀ v, TorusFirstTreesInputChart (P v))
    (coef : Bool → Fin (r+1) → ℂ)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (u rB rW s ε : ℝ) (hu : 0 < u) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hq : 2*s + ε ≤ C.externalExponent)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix K.weights y).det ≠ 0) :
    let Γ := rgPeriodLattice T.basis
    let support v := rgTorusPatternSupport (P v)
    let q := 2*s + ε
    let mf := movingFastCovarianceSymbol (sourceFastSetup F p)
    let ms := K.externalMultiplier p
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y mf) x z
    let input v := torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) (coef true v + coef false v)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y mf) input)‖ *
      Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    let place b v := torusFirstTreesMovingSupportActivity (ch b v).selected C u rB rW q
      (2*s*(3*(support v).card))
      (coef b v * ((P v).val.toList.map (rgBerezinEdgeCoefficient T K.weights y)).prod)
      ((ch b v).patchMatrix K.weights y).det
    let bound := firstTreePatternTupleWeight support (fun v => place true v + place false v) k id
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro Γ support q mf ms k input wt place bound
  let select (E : Finset (Fin (r+1))) v : Bool := decide (v ∈ E)
  let subInput E v := torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) (coef (select E v) v)
  let spatialWeight (U : Finset (Fin (2*d))) :=
    Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
  let subWt E U := ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesMovingSiteCovariance T y mf) (subInput E))‖ * spatialWeight U
  let subBound E := firstTreePatternTupleWeight support (fun v => place (select E v) v) k id
  have hweight v (z : ℂ) : torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) z =
      z • torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) 1 := by
    simp only [torusFirstTrees_movingSiteInput_eq_weightedWord, one_mul, smul_smul]
  have hwt (U : Finset (Fin (2*d))) : wt U ≤ ∑ E, subWt E U := by
    let X v := torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) 1
    have H := torusFirstTrees_cumulantCoord_norm_le_split
      (torusFirstTreesMovingSiteCovariance T y mf) X (coef true) (coef false) U
    simp only [subWt, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    convert H using 1
    · have he : input = fun v => (coef true v + coef false v) • X v := by
        funext v
        exact hweight v _
      rw [he]
    · apply Finset.sum_congr rfl
      intro E _
      have he : subInput E = fun v => (E.piecewise (coef true) (coef false) v) • X v := by
        funext v
        change torusFirstTreesMovingSiteInput K.weights y ms rB rW out (P v) (coef (select E v) v) =
          (E.piecewise (coef true) (coef false) v) • X v
        rw [hweight v (coef (select E v) v)]
        unfold select Finset.piecewise
        by_cases hv : v ∈ E <;> simp [hv, X]
      rw [he]
  have hB : (∑ E, subBound E) = bound := by
    let trees := ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
      ∏ j : Fin r, firstTreeSupportEdge k (support (firstTreeLabelledParent F j)) (support j.succ)
    have hshape (f : Fin (r+1) → ℝ≥0∞) : firstTreePatternTupleWeight support f k id =
        (∏ v, f v) * trees := by
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm trees
      rw [Finset.mul_sum]
      rfl
    simp only [bound, subBound, hshape, ← Finset.sum_mul]
    congr 1
    rw [Fintype.prod_add]
    apply Finset.sum_congr rfl
    intro E _
    have he (v : Fin (r+1)) : place (select E v) v = E.piecewise (place true) (place false) v := by
      unfold select Finset.piecewise
      by_cases hv : v ∈ E <;> simp [hv]
    simp_rw [he]
    rw [Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]
  have hmajor (E : Finset (Fin (r+1))) :=
    torusFirstTrees_movingSiteTuple_le_of_class T
      (fun v => (ch (select E v) v).a) (fun v => (ch (select E v) v).b) P
      (fun v => (ch (select E v) v).selected) (fun v => (ch (select E v) v).size_eq)
      (fun v => (ch (select E v) v).black_range) (fun v => (ch (select E v) v).white_range)
      y hy₀ hy₁ hy₂ F K p hfast hmu hsmall hprofile u rB rW s ε hu hrB hrW hs hε hq
      out marks hmarks (fun v => coef (select E v) v) (fun v => hdet (select E v) v)
  have hsum (F : Finset (Fin (2*d)) → Prop) [DecidablePred F] :
      (∑ U, ENNReal.ofReal (if F U then wt U else 0)) ≤ ∑ E, ∑ U,
        ENNReal.ofReal (if F U then subWt E U else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro U _
    by_cases hF : F U
    · simp only [hF, ite_true]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun E _ => by dsimp [subWt]; positivity)]
      exact ENNReal.ofReal_le_ofReal (hwt U)
    · simp [hF]
  constructor
  · have h := hsum (fun _ => True)
    simp only [ite_true] at h
    exact h.trans ((Finset.sum_le_sum fun E _ => (hmajor E).1).trans_eq hB)
  · intro root
    apply (hsum (fun U => root ∈ U)).trans
    let L := ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
      Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1))
    apply le_trans (Finset.sum_le_sum (fun E _ => (hmajor E).2 root) :
      _ ≤ ∑ E, subBound E * L)
    rw [← Finset.sum_mul, hB]

end TiltedIsing.Impl.RG
