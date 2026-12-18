-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualSiteTupleBound
import Mathlib.Tactic

/-! # Split coefficients in the original physical tuple series -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Sum the norms after expanding the scalar at every labelled input.
The bound retains the same original external monomial. -/
theorem torusFirstTrees_cumulantCoord_norm_le_split
    {V : Type*} [Fintype V] [LinearOrder V] {m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (X : V → GaussianExternalAlgebra m d)
    (f g : V → ℂ) (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C (fun j => (f j + g j) • X j))‖ ≤
      ∑ S : Finset V, ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun j => (S.piecewise f g j) • X j))‖ := by
  simp only [firstTreeCovarianceCumulant_smul_inputs, map_smul, norm_smul, norm_prod]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ j, (‖f j‖ + ‖g j‖) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_add_le _ _)
    _ = ∑ S : Finset V, (∏ j ∈ S, ‖f j‖) * ∏ j ∈ Sᶜ, ‖g j‖ := Fintype.prod_add _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      have h (j : V) : ‖S.piecewise f g j‖ = S.piecewise (fun i => ‖f i‖) (fun i => ‖g i‖) j := by
        unfold Finset.piecewise
        split <;> rfl
      simp_rw [h]
      rw [Finset.prod_piecewise, Finset.univ_inter, Finset.compl_eq_univ_sdiff]

/-- The paired physical tuple with split scalars is bounded by the
positive support-tree weights of the sum of the two chart activities.
Each choice has its own chart per input and the same original supports. -/
theorem torusFirstTrees_physicalSiteTuple_split_le
    {r d : ℕ} (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (P : Fin (r+1) → RGTorusPattern T)
    (ch : Bool → ∀ v, TorusFirstTreesInputChart (P v))
    (coef : Bool → Fin (r+1) → ℂ)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (hdet : ∀ b v, coef b v ≠ 0 → ((ch b v).patchMatrix D.cutoff.weights y).det ≠ 0)
    (Cg u : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let support v := rgTorusPatternSupport (P v)
    let q := 2*s + ε
    let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstStepActualFastPhysicalValue D.cutoff y) x z
    let input v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1)
      out (P v) (coef true v + coef false v)
    let wt (U : Finset (Fin (2*d))) := ‖(monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y) input)‖ *
        Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γm τ Cg u W B →
    let place b v := ENNReal.ofReal ((ch b v).activity D y q (c*Real.exp q) (coef b v) W B *
      Real.exp (2*s*(3*(support v).card)))
    let bound := firstTreePatternTupleWeight support (fun v => place true v + place false v) k id
    (∑ U, ENNReal.ofReal (wt U)) ≤ bound ∧
      ∀ root : Fin (2*d), (∑ U, ENNReal.ofReal (if root ∈ U then wt U else 0)) ≤
        bound * ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
          Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1)) := by
  intro Γ Γm τ support q k input wt W B hrep place bound
  let select (E : Finset (Fin (r+1))) v : Bool := decide (v ∈ E)
  let subInput E v := torusFirstTreesPhysicalSiteInput D y (c/Real.sqrt D.cutoff.d.1)
    (c*Real.sqrt D.cutoff.d.1) out (P v) (coef (select E v) v)
  let spatialWeight (U : Finset (Fin (2*d))) :=
    Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out))
  let subWt E U := ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesPhysicalSiteCovariance T D.cutoff y) (subInput E))‖ * spatialWeight U
  let subBound E := firstTreePatternTupleWeight support (fun v => place (select E v) v) k id
  have hwt (U : Finset (Fin (2*d))) : wt U ≤ ∑ E, subWt E U := by
    let X v := ((torusFirstTreesPatternWord (P v)).map
      (fun p => ExteriorAlgebra.ι ℂ (torusFirstTreesPhysicalSiteVector T D y
        (c/Real.sqrt D.cutoff.d.1) (c*Real.sqrt D.cutoff.d.1) out p))).prod
    have H := torusFirstTrees_cumulantCoord_norm_le_split
      (torusFirstTreesPhysicalSiteCovariance T D.cutoff y) X (coef true) (coef false) U
    rw [show (∑ E, subWt E U) = (∑ E, ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant
      (torusFirstTreesPhysicalSiteCovariance T D.cutoff y) (subInput E))‖) * spatialWeight U from
      (Finset.sum_mul ..).symm]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    convert H using 1
    · rfl
    · apply Finset.sum_congr rfl
      intro E _
      have he : subInput E = fun v => (E.piecewise (coef true) (coef false) v) • X v := by
        funext v
        unfold subInput select torusFirstTreesPhysicalSiteInput Finset.piecewise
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
  have hmajor (E : Finset (Fin (r+1))) := torusFirstTrees_physicalSiteTuple_le T D P
    (fun v => ch (select E v) v) y hy0 hy1 hy2 s ε c hs hε hc (fun v => coef (select E v) v)
    out marks hmarks (fun v => hdet (select E v) v) Cg u W B hrep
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
    simp only [if_true] at h
    exact h.trans ((Finset.sum_le_sum fun E _ => (hmajor E).1).trans_eq hB)
  · intro root
    apply (hsum (fun U => root ∈ U)).trans
    let L := ENNReal.ofReal (2 * ∑ v, ∑ x ∈ support v,
      Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ x.1 (out root).1))
    apply le_trans (Finset.sum_le_sum (fun E _ => (hmajor E).2 root) :
      _ ≤ ∑ E, subBound E * L)
    rw [← Finset.sum_mul, hB]

end TiltedIsing.Impl.RG
