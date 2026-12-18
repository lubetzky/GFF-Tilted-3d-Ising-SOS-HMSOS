-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedDefectOrder
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteCluster

/-! # The planar comparison on the common sample grid

The planar Wick histories use the same incoming coefficient, retained
word, and order factorial as the torus logarithm. The signed defect
is their exact difference before localization.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

open Classical in
/-- The grouped planar shell coefficient on the finite sample grid,
with the connected factorial and the signed exterior output. -/
@[expose] noncomputable def taylorSupportPlanarOrder (P : GMT20Parameters) (c0 L : ℝ)
    (N k : ℕ) (z : ℂ) (r : ℕ) (Y : Algebra (taylorJetDim N))
    (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ) :
    Algebra (taylorJetDim N) :=
  let X := fun g : Fin (2*taylorJetDim N) =>
    (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
  let b := monomialBasis (taylorJetDim N)
  ((r+1).factorial : ℂ)⁻¹ • ∑ U,
    if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧ anchor U i ∈ (U i).image X then
      (∏ i, b.repr Y (U i)) •
        ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
          balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
            (P.taylorTupleLiftIntegrand c0 L N k z U E (anchor U))
    else 0

/-- At every connected order, the common-grid comparison is the
actual normalized shell coefficient minus the grouped planar one.
An inadmissible tuple contributes zero by the input support property. -/
theorem siteLogCoefficient_sub_taylorSupportPlanarOrder_eq
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) (r : ℕ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card)
    (anchor : (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
    (hanchor : ∀ U i, (U i).Nonempty → anchor U i ∈ (U i).image (fun g =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position)) :
    siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z) Y (r+1) -
        P.taylorSupportPlanarOrder c0 L N k z r Y anchor =
      P.taylorSupportDefectOrder c0 L N k z r ((monomialBasis (taylorJetDim N)).repr Y) anchor := by
  classical
  rw [siteLogCoefficient, cumulant_diagSub_eq_sum, taylorSupportPlanarOrder,
    taylorSupportDefectOrder, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs with h
  · rw [← smul_sub]
    rfl
  · have hv : ∏ i, (monomialBasis (taylorJetDim N)).repr Y (U i) = 0 := by
      by_contra hn
      apply h
      intro i
      have hcoeff : (monomialBasis (taylorJetDim N)).repr Y (U i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
      obtain ⟨hne,heven⟩ := hY (U i) hcoeff
      exact ⟨hne,heven,hanchor U i hne⟩
    rw [hv, zero_smul, sub_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
