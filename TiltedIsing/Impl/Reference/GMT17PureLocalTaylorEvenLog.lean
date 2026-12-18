-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling

/-! # Even-sector stability of the exact logarithm

Changing the sign of every generator leaves the covariance unchanged.
The logarithm therefore preserves even support, including after
coordinatewise summation. This gives the sector hypothesis needed for
successive Taylor subtractions.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

variable {d : ℕ}

/-- The sign reweighting is the identity exactly on even exterior
support. -/
theorem siteScaleBy_neg_one_eq_self_iff (Y : Algebra d) :
    siteScaleBy (fun _ => (-1 : ℂ)) Y = Y ↔
      ∀ S, (monomialBasis d).coord S Y ≠ 0 → Even S.card := by
  constructor
  · intro h S hn
    have he := congrArg ((monomialBasis d).coord S) h
    rw [coord_siteScaleBy, Finset.prod_const] at he
    exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
      (mul_right_cancel₀ hn (he.trans (one_mul _).symm))
  · intro h
    apply (monomialBasis d).ext_elem
    intro S
    rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, coord_siteScaleBy,
      Finset.prod_const]
    by_cases hn : (monomialBasis d).coord S Y = 0
    · rw [hn, mul_zero]
    · rw [(h S hn).neg_one_pow, one_mul]

/-- Every connected coefficient of an even interaction stays in the
even exterior sectors. -/
theorem siteLogCoefficient_even_of_even (C : Matrix (Fin d) (Fin d) ℂ) (Y : Algebra d)
    (hY : ∀ S, (monomialBasis d).coord S Y ≠ 0 → Even S.card)
    (n : ℕ) (S : Finset (Fin (2*d)))
    (hn : (monomialBasis d).coord S (siteLogCoefficient C Y n) ≠ 0) : Even S.card := by
  have h := siteLogCoefficient_siteScaleBy C (fun _ => (-1 : ℂ)) Y n
  have hmat : (Matrix.of fun i j => (-1 : ℂ) * C i j * (-1)) = C := by
    ext i j
    simp
  rw [(siteScaleBy_neg_one_eq_self_iff Y).mpr hY, hmat] at h
  exact (siteScaleBy_neg_one_eq_self_iff _).mp h.symm S hn

/-- The entire logarithm has even support, using its actual
coordinatewise series. -/
theorem siteLogSum_even_of_even (C : Matrix (Fin d) (Fin d) ℂ) (Y : Algebra d)
    (hY : ∀ S, (monomialBasis d).coord S Y ≠ 0 → Even S.card)
    (S : Finset (Fin (2*d)))
    (hS : (monomialBasis d).coord S (siteLogSum C Y) ≠ 0) : Even S.card := by
  by_contra! hn
  apply hS
  rw [siteLogSum, coord_basisTsum]
  have hw (n : ℕ) : (monomialBasis d).coord S (siteLogCoefficient C Y n) = 0 :=
    not_not.mp (fun h => hn (siteLogCoefficient_even_of_even C Y hY n S h))
  simp only [hw, tsum_zero]

end TiltedIsing.Impl.Reference.SiteCluster
