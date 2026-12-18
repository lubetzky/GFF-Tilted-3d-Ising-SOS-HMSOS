-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorBalancedDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualDefectSum
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedComparison

/-! # Exact grouped comparison for a tuple of Taylor monomials

Every balanced role choice uses its own physical Wick family, but
the lifts are defined on the original support tuple. Both sides of
the finite-size comparison use the same signs and interpolation cube.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Once the role, history and site positions are fixed the planar
integrand is continuous in the interpolation parameters. -/
theorem continuous_taylorLiftedWickIntegrand
    (P : GMT20Parameters) (c0 ℓ : ℝ) (z : ℂ) {r q : ℕ}
    (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
    (black white : Fin q → Fin (r+1)) (h : ContractionHistory q T.val.toList.length)
    (x y : Fin q → TaylorLiftSite) (anchor : Fin (r+1) → ℝ × ℝ) :
    Continuous (taylorLiftedWickIntegrand P c0 ℓ z T black white h x y anchor) := by
  unfold taylorLiftedWickIntegrand
  dsimp only
  exact continuous_const.mul (continuous_const.mul
    ((continuous_wickResidualDet T.val T.property black white _ h).mul continuous_const))

/-- Grouped planar integrand indexed by the original balanced choices
on the tuple of incoming supports. -/
@[expose] noncomputable def taylorTupleLiftIntegrand (P : GMT20Parameters) (c0 L : ℝ)
    (N k : ℕ) (z : ℂ) {r : ℕ}
    (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N)))
    (E : BalancedWickChoice (genBlack ∘ tupleGen U))
    (anchor : Fin (r+1) → ℝ × ℝ)
    (T : Finset (ForestPair (Fin (r+1))))
    (h : ContractionHistory (firstTreeRoleCount
      (firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val) .fastBlack) T.toList.length)
    (t : T → ℝ) : ℂ :=
  let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
  let f := balancedWickFamily (tupleFamily U) E
  let X := scaleOneTaylorLiftSite L k ∘ (taylorJetEquiv N).symm ∘ genSite ∘ tupleGen U
  if hT : T ∈ wickSpanningTrees then
    taylorLiftedWickIntegrand P c0 (L / (2 : ℝ)^k) z ⟨T,hT⟩ f.blackVertex f.whiteVertex h
      (X ∘ firstTreeRoleBlackSlot role E.property) (X ∘ firstTreeRoleWhiteSlot role E.property) anchor t
  else 0

/-- The normalized torus cumulant of an even Taylor support tuple
minus its grouped planar counterpart is the signed sum of the
differences of the two integrands. -/
theorem gaussianCovarianceJointCumulant_taylorTuple_sub_eq_liftDefect
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) {r : ℕ}
    (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (heven : ∀ i, Even (U i).card)
    (anchor : Fin (r+1) → ℝ × ℝ) :
    let C := P.normalizedTaylorJetCov c0 L N k z
    let a := tupleFamily U
    let colour := genBlack ∘ tupleGen U
    let G := genSite ∘ tupleGen U
    let e := fun o => (Pi.single (tupleGen U o) 1 : GeneratorSpace (taylorJetDim N))
    let F := fun E => taylorTupleLiftIntegrand P c0 L N k z U E anchor
    gaussianCovarianceJointCumulant C (fun i => diagSub (taylorJetDim N) (monomialBasis _ (U i))) -
      (∑ E : BalancedWickChoice colour, balancedWickSum a E e (F E)) =
      ∑ E : BalancedWickChoice colour, balancedWickSum a E e
        (fun T h t => balancedWickIntegrand C a E G G T h t - F E T h t) := by
  intro C a colour G e F
  have hv : firstTreeOriginalFastVectors colour G G + (fun o => (0, e o)) = tupleVec U := by
    funext o
    simp only [Pi.add_apply, firstTreeOriginalFastVectors, tupleVec, Prod.mk_add_mk, add_zero,
      zero_add, colour, G, e, Function.comp_apply, fastVector_eq]
  rw [← tupleFamily_insertion_fun, ← hv]
  apply gaussianCovarianceJointCumulant_sub_eq_balancedWickDefect_of_integrable C a colour G G e
  · intro i
    simpa only [a, tupleFamily, List.length_ofFn] using heven i
  · intro E T hT h _
    unfold F taylorTupleLiftIntegrand
    dsimp only
    simp only [dite_eq_left hT]
    exact (continuous_taylorLiftedWickIntegrand P c0 _ z ⟨T,hT⟩ _ _ _ _ _ _).continuousOn.integrableOn_compact
      isCompact_Icc

end TiltedIsing.Impl.Reference.GMT20Parameters
