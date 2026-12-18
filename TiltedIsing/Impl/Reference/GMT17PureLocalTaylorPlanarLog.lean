-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarOrder
import all TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries

/-! # Signed shell comparison after summing the connected orders

Coordinatewise absolute convergence permits subtraction of the planar
shell sum from the torus shell logarithm on their common grid.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

private theorem siteLogSum_sub_basisTsum_eq_of_summable {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (Y : Algebra d) (Q D : ℕ → Algebra d)
    (horder : ∀ r, siteLogCoefficient C Y (r+1) - Q r = D r)
    (htorus : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (siteLogCoefficient C Y n)‖)
    (hdefect : ∀ S, Summable fun r => ‖(monomialBasis d).coord S (D r)‖) :
    (∀ S, Summable fun r => ‖(monomialBasis d).coord S (Q r)‖) ∧
      siteLogSum C Y - basisTsum (monomialBasis d) Q = basisTsum (monomialBasis d) D := by
  let b := monomialBasis d
  have hplanar (r : ℕ) : Q r = siteLogCoefficient C Y (r+1) - D r := by
    rw [← horder, sub_sub_cancel]
  have htorus' S : Summable fun r => ‖b.coord S (siteLogCoefficient C Y (r+1))‖ :=
    (summable_nat_add_iff (f := fun n => ‖b.coord S (siteLogCoefficient C Y n)‖) 1).mpr (htorus S)
  have hsum S : Summable fun r => ‖b.coord S (Q r)‖ := by
    refine Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => ?_)
      ((htorus' S).add (hdefect S))
    rw [hplanar, map_sub]
    exact norm_sub_le _ _
  refine ⟨hsum, b.ext_elem fun S => ?_⟩
  change b.repr (siteLogSum C Y - basisTsum b Q) S = b.repr (basisTsum b D) S
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, map_sub, siteLogSum,
    coord_basisTsum, coord_basisTsum, coord_basisTsum]
  rw [tsum_eq_zero_add' (f := fun n => b.coord S (siteLogCoefficient C Y n))
      ((htorus' S).of_norm), siteLogCoefficient_zero, map_zero, zero_add,
    ← ((htorus' S).of_norm).tsum_sub ((hsum S).of_norm)]
  apply tsum_congr
  intro r
  rw [← map_sub, horder]

/-- If the torus and the signed defect are absolutely summable in
every exterior coordinate, the planar comparison is also absolutely
summable, and their signed coefficient identities assemble in the
finite site algebra. -/
theorem siteLogSum_sub_taylorSupportPlanarSum_eq_of_summable
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card)
    (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) → Fin (r+1) → ℝ × ℝ)
    (hanchor : ∀ r U i, (U i).Nonempty → anchor r U i ∈ (U i).image (fun g =>
      (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position)) :
    let b := monomialBasis (taylorJetDim N)
    let C := P.normalizedTaylorJetCov c0 L N k z
    let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r Y (anchor r)
    let D := fun r => P.taylorSupportDefectOrder c0 L N k z r (b.repr Y) (anchor r)
    (∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient C Y n)‖) →
    (∀ S, Summable fun r => ‖b.coord S (D r)‖) →
    (∀ S, Summable fun r => ‖b.coord S (Q r)‖) ∧
      siteLogSum C Y - basisTsum b Q = basisTsum b D := by
  intro b C Q D htorus hdefect
  have horder (r : ℕ) : siteLogCoefficient C Y (r+1) - Q r = D r :=
    P.siteLogCoefficient_sub_taylorSupportPlanarOrder_eq c0 L N k z r Y hY (anchor r) (hanchor r)
  exact siteLogSum_sub_basisTsum_eq_of_summable C Y Q D horder htorus hdefect

end TiltedIsing.Impl.Reference.GMT20Parameters
