-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorHistoryOrders
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorBalancedDefect
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeMomentumSupport

/-! # Connected Wick graphs of the fixed-order log

Expand the actual fixed-order logarithm by the connected pairings of
its complete monomials. This retains the signed covariance product,
the exterior word, and the factorial at every shell vertex. For a
diagonal mode covariance the matching of the two labels of each line
is imposed by the covariance entry. This is the algebraic step of the
GMT20 Appendix B limit (arXiv:1904.07526).
-/

public section

open Classical

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- The sum of the connected pairings for one choice of fast
occurrences. The output exterior generators keep their order. -/
@[expose] noncomputable def balancedWickGraphPolynomial {d m r n : ℕ} {colour : Fin n → Bool}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily (Fin (r+1)) n)
    (E : BalancedWickChoice colour) (b w : Fin n → Fin m) (e : Fin n → GeneratorSpace d) :
    Algebra d :=
  let role := firstTreeChoiceRole colour E.val
  let f := balancedWickFamily a E
  let M := C.submatrix (b ∘ firstTreeRoleBlackSlot role E.property)
    (w ∘ firstTreeRoleWhiteSlot role E.property)
  (f.wickSign * ∑ σ : Equiv.Perm (Fin (firstTreeRoleCount role .fastBlack)),
    if (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient M σ else 0) •
    ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
      (e ∘ firstTreeRoleExternalSlot role E.property)

private theorem cumulant_tuple_eq_sum_balancedWickGraphs {d r : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (U : Fin (r+1) → Finset (Fin (2*d)))
    (heven : ∀ i, Even (U i).card) :
    let a := tupleFamily U
    let colour := genBlack ∘ tupleGen U
    let g := genSite ∘ tupleGen U
    let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace d)
    gaussianCovarianceJointCumulant C (fun i => diagSub d (monomialBasis d (U i))) =
      ∑ E : BalancedWickChoice colour, balancedWickGraphPolynomial C a E g g e := by
  intro a colour g e
  have hv : firstTreeOriginalFastVectors colour g g + (fun o => (0, e o)) = tupleVec U := by
    funext o
    simp only [Pi.add_apply,firstTreeOriginalFastVectors,tupleVec,Prod.mk_add_mk,add_zero,
      zero_add,colour,g,e,Function.comp_apply,fastVector_eq]
  have ha (i : Fin (r+1)) : Even (a.words i).length := by
    simpa only [a,tupleFamily,List.length_ofFn] using heven i
  rw [← tupleFamily_insertion_fun, ← hv, firstTreeActualCumulant_balanced_choices C a colour g g e]
  have hchoices :
      (∑ S ∈ (Finset.univ : Finset (Finset _)).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole colour S) .fastBlack =
          firstTreeRoleCount (firstTreeChoiceRole colour S) .fastWhite),
        gaussianCovarianceJointCumulant C
          (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour S) g g e))) =
      ∑ E : BalancedWickChoice colour, gaussianCovarianceJointCumulant C
        (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E.val) g g e)) :=
    Finset.sum_subtype _ (by intro E; simp [eq_comm]) _
  rw [hchoices]
  apply Finset.sum_congr rfl
  intro E _
  rw [firstTreeBalancedChoice_cumulant C a _ E.property g g e,
    diracBerezinCumulant_wick_graph_sum _ _ _ _ _ (firstTreeOccurrenceRelabel_even a _ ha)]
  rfl

/-- The mixed coefficient expanded into signed connected Wick
polynomials of its even input monomials. -/
theorem siteMixedLogCoefficient_eq_signedWickGraphs_of_even_inputs {d r : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W : Fin (r+1) → Algebra d)
    (hW : ∀ i S, (monomialBasis d).repr (W i) S ≠ 0 → Even S.card) :
    siteMixedLogCoefficient C W =
      ∑ U : Fin (r+1) → Finset (Fin (2*d)),
        (((r+1).factorial : ℂ)⁻¹ * ∏ i, (monomialBasis d).repr (W i) (U i)) •
          ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
            balancedWickGraphPolynomial C (tupleFamily U) E
              (genSite ∘ tupleGen U) (genSite ∘ tupleGen U)
              (fun o => Pi.single (tupleGen U o) 1) := by
  rw [siteMixedLogCoefficient_eq_sum]
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : ∀ i, Even (U i).card
  · rw [siteMixedLogCoefficient, cumulant_tuple_eq_sum_balancedWickGraphs C U h,
      smul_smul]
    exact congrArg (fun α : ℂ => α • _) (mul_comm _ _)
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : (∏ i, (monomialBasis d).repr (W i) (U i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (not_ne_iff.mp (mt (hW i (U i)) hi))
    rw [hz, mul_zero, zero_smul, zero_smul]

/-- The actual fixed total order is the finite signed sum over
the incoming orders, even support tuples, and connected pairings. -/
theorem siteLogTotalOrder_eq_signedWickGraphs_of_even_inputs {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W : ℕ → Algebra d) (n : ℕ)
    (hW : ∀ j S, (monomialBasis d).repr (W j) S ≠ 0 → Even S.card) :
    siteLogTotalOrder C W n =
      ∑ u ∈ positiveIncomingOrdersOfDegree n,
        ∑ U : Fin (u.1+1) → Finset (Fin (2*d)),
          (((u.1+1).factorial : ℂ)⁻¹ * ∏ i, (monomialBasis d).repr (W (u.2 i)) (U i)) •
            ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
              balancedWickGraphPolynomial C (tupleFamily U) E
                (genSite ∘ tupleGen U) (genSite ∘ tupleGen U)
                (fun o => Pi.single (tupleGen U o) 1) := by
  unfold siteLogTotalOrder
  exact Finset.sum_congr rfl (fun u _ =>
    siteMixedLogCoefficient_eq_signedWickGraphs_of_even_inputs C _ (fun i => hW (u.2 i)))

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The actual unprojected mode coefficient is a signed connected Wick
sum with the original endpoint coefficients and diagonal covariance.
Supports are restricted to the exact vertex momentum equations. -/
theorem taylorUnprojectedModeShellOrder_eq_signedWickGraphs
    (P : GMT20Parameters) (c0 t L : ℝ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ) :
    let d := irDim c0 L
    let V q := rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k q) +
      if q = 0 then (t : ℂ) • localQuartic c0 L else 0
    let W q := ExteriorAlgebra.map (splitModeGen d) (V q)
    let C := Matrix.diagonal (P.shellCovariance c0 L k (z k))
    siteLogTotalOrder C W (n+1) =
      ∑ u ∈ positiveIncomingOrdersOfDegree (n+1),
        ∑ U ∈ (Finset.univ : Finset (Fin (u.1+1) → Finset (Fin (2*d)))).filter
            (fun U => ∀ i, ∑ j ∈ U i, signedSplitModeMomentum c0 L j = 0),
          (((u.1+1).factorial : ℂ)⁻¹ * ∏ i, (monomialBasis d).repr (W (u.2 i)) (U i)) •
            ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
              balancedWickGraphPolynomial C (tupleFamily U) E
                (genSite ∘ tupleGen U) (genSite ∘ tupleGen U)
                (fun o => Pi.single (tupleGen U o) 1) := by
  intro d V W C
  have hs j S (hS : (monomialBasis d).repr (W j) S ≠ 0) :=
    P.taylorUnprojectedModeInput_support c0 t L z r k j S hS
  rw [siteLogTotalOrder_eq_signedWickGraphs_of_even_inputs C W _ (fun j S hS => (hs j S hS).2)]
  apply Finset.sum_congr rfl
  intro u _
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro U hU hnot
  have hm : ¬∀ i, (∑ j ∈ U i, signedSplitModeMomentum c0 L j) = 0 :=
    fun h => hnot (Finset.mem_filter.mpr ⟨hU,h⟩)
  obtain ⟨i,hi⟩ := not_forall.mp hm
  have hz : (∏ i, (monomialBasis d).repr (W (u.2 i)) (U i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i)
      (not_ne_iff.mp (fun h => hi (hs (u.2 i) (U i) h).1))
  rw [hz,mul_zero,zero_smul]

end TiltedIsing.Impl.Reference.GMT20Parameters
