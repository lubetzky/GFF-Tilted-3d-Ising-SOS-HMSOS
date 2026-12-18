-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureSeamDet
public import TiltedIsing.External.Defs.SquareTorusOrientationMatchingToTorus
public import TiltedIsing.Impl.Dimers.PatternAlgebraBerezin

/-!
# Matching rows in the square-torus Kasteleyn matrix

The square-torus Fourier coordinates reflect the second coordinate so the
three honeycomb offsets become `(0,1)`, `(1,0)`, and `(0,0)`. This module
connects an orientation matching to those matrix rows (§5.1 [`sec:fat-determinant`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators

/-- Fourier row coordinates, with the second coordinate reflected. -/
noncomputable def squareTorusReflectedCoordinateEquiv (n : ℕ) :
    (HexCoord ⧸ squareHoneycombPeriod n) ≃
      (ZMod (n + 3) × ZMod (n + 3)) where
  toFun q :=
    let r := squareTorusCoordinateEquiv n q
    (r.1, -r.2)
  invFun q := squareTorusCoordinateEquiv n |>.symm (q.1, -q.2)
  left_inv q := by
    simp [squareTorusCoordinateEquiv]
  right_inv q := by
    simp

@[simp] theorem squareTorusReflectedCoordinateEquiv_mk (n : ℕ) (p : HexCoord) :
    squareTorusReflectedCoordinateEquiv n (QuotientAddGroup.mk p) =
      ((p.1 : ZMod (n + 3)), -(p.2 : ZMod (n + 3))) := by
  simp [squareTorusReflectedCoordinateEquiv]

theorem squareTorusReflectedCoordinateEquiv_add (n : ℕ)
    (q r : HexCoord ⧸ squareHoneycombPeriod n) :
    squareTorusReflectedCoordinateEquiv n (q + r) =
      squareTorusReflectedCoordinateEquiv n q +
        squareTorusReflectedCoordinateEquiv n r := by
  obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective r
  have hmk : (QuotientAddGroup.mk p : HexCoord ⧸ squareHoneycombPeriod n) +
      QuotientAddGroup.mk r = QuotientAddGroup.mk (p + r) := by
    exact (map_add (QuotientAddGroup.mk' (squareHoneycombPeriod n)) p r).symm
  rw [hmk]
  rw [squareTorusReflectedCoordinateEquiv_mk,
    squareTorusReflectedCoordinateEquiv_mk,
    squareTorusReflectedCoordinateEquiv_mk]
  ext <;> simp [HexCoord] <;> ring

/-- A black edge becomes one of the three reflected Fourier offsets. -/
theorem squareTorusReflectedCoordinateEquiv_neighbor (n : ℕ)
    (q : HexCoord ⧸ squareHoneycombPeriod n) (i : Fin 3) :
    squareTorusReflectedCoordinateEquiv n
        (quotientNeighbor (squareHoneycombPeriod n) (q, true) i).1 =
      squareTorusReflectedCoordinateEquiv n q + squareTorusFourierOffset n i := by
  have hblack :
      (quotientNeighbor (squareHoneycombPeriod n) (q, true) i).1 =
        q + QuotientAddGroup.mk (honeycombOffset i) := by
    simp [quotientNeighbor]
  rw [hblack, squareTorusReflectedCoordinateEquiv_add]
  fin_cases i <;>
    simp [squareTorusReflectedCoordinateEquiv_mk, honeycombOffset,
      squareTorusFourierOffset]

/-- The reflected-coordinate permutation induced by a torus matching. -/
noncomputable def squareTorusOrientationMatchingPerm {n : ℕ}
    (M : SquareTorusOrientationMatching n) :
    Equiv.Perm (ZMod (n + 3) × ZMod (n + 3)) :=
  (squareTorusReflectedCoordinateEquiv n).symm.trans
    ((torusMatchingPerm M.toTorus).trans
      (squareTorusReflectedCoordinateEquiv n))

/-- The matching permutation sends each row to the selected honeycomb offset. -/
theorem squareTorusOrientationMatchingPerm_apply (n : ℕ)
    (M : SquareTorusOrientationMatching n)
    (q : HexCoord ⧸ squareHoneycombPeriod n) :
    squareTorusOrientationMatchingPerm M
        (squareTorusReflectedCoordinateEquiv n q) =
      squareTorusReflectedCoordinateEquiv n q +
        squareTorusFourierOffset n (M.val (q, true)) := by
  simp only [squareTorusOrientationMatchingPerm, Equiv.trans_apply,
    Equiv.symm_apply_apply, torusMatchingPerm_apply]
  exact squareTorusReflectedCoordinateEquiv_neighbor n q (M.val (q, true))

/-- A matching contributes its orientation weight in every untwisted row. -/
theorem squareTorusKasteleynMatrix_offsetEntry (n : ℕ)
    (w : LiquidHoneycombWeights) (q : ZMod (n + 3) × ZMod (n + 3))
    (i : Fin 3) :
    squareTorusKasteleynMatrix n w q (q + squareTorusFourierOffset n i) =
      (planeOrientationWeight w i : ℂ) := by
  have h10 : (1 : ZMod (n + 3)) ≠ 0 := by
    intro h
    have hdiv : n + 3 ∣ 1 :=
      (ZMod.natCast_eq_zero_iff 1 (n + 3)).mp h
    have hle : n + 3 ≤ 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have h01 : (0 : ZMod (n + 3)) ≠ 1 := Ne.symm h10
  fin_cases i <;>
    simp [squareTorusKasteleynMatrix, squareTorusFourierOffset,
      planeOrientationWeight, h10, h01]

/-- A matching contributes its orientation weight in every untwisted row. -/
theorem squareTorusKasteleynMatrix_matchingEntry (n : ℕ)
    (w : LiquidHoneycombWeights) (M : SquareTorusOrientationMatching n)
    (q : ZMod (n + 3) × ZMod (n + 3)) :
    squareTorusKasteleynMatrix n w q
        (squareTorusOrientationMatchingPerm M q) =
      (planeOrientationWeight w
        (M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true)) : ℂ) := by
  classical
  let q' := (squareTorusReflectedCoordinateEquiv n).symm q
  have hperm := squareTorusOrientationMatchingPerm_apply n M q'
  have hq : squareTorusReflectedCoordinateEquiv n q' = q := by simp [q']
  have hperm' : squareTorusOrientationMatchingPerm M q =
      q + squareTorusFourierOffset n (M.val (q', true)) := by
    simpa [hq] using hperm
  rw [hperm']
  exact squareTorusKasteleynMatrix_offsetEntry n w q (M.val (q', true))

/-- The product of all matching entries is the positive square-torus
matching weight. -/
theorem squareTorusKasteleynMatrix_matchingProduct (n : ℕ)
    (w : LiquidHoneycombWeights) (M : SquareTorusOrientationMatching n) :
    (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusKasteleynMatrix n w q (squareTorusOrientationMatchingPerm M q)) =
      (squareTorusMatchingWeight w M : ℂ) := by
  classical
  rw [show (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusKasteleynMatrix n w q (squareTorusOrientationMatchingPerm M q)) =
      ∏ q : ZMod (n + 3) × ZMod (n + 3),
        (planeOrientationWeight w
          (M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true) : Fin 3) : ℂ) by
        apply Finset.prod_congr rfl
        intro q hq
        exact squareTorusKasteleynMatrix_matchingEntry n w M q]
  unfold squareTorusMatchingWeight
  calc
    (∏ q : ZMod (n + 3) × ZMod (n + 3),
        (planeOrientationWeight w
          (M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true) : Fin 3) : ℂ)) =
      (∏ q : HexCoord ⧸ squareHoneycombPeriod n,
        (planeOrientationWeight w (M.val (q, true)) : ℂ)) := by
          exact Equiv.prod_comp (squareTorusReflectedCoordinateEquiv n).symm
            (fun q => (planeOrientationWeight w (M.val (q, true)) : ℂ))
    _ = (∏ q : HexCoord ⧸ squareHoneycombPeriod n,
        planeOrientationWeight w (M.val (q, true)) : ℝ) := by simp

/-- The factor contributed by a matching edge that crosses the first seam. -/
noncomputable def squareTorusMatchingXSeamFactor (n : ℕ)
    (α : ℂ) (M : SquareTorusOrientationMatching n)
    (q : ZMod (n + 3) × ZMod (n + 3)) : ℂ :=
  if M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true) = 1 ∧
      q.1.val + 1 = n + 3 then α else 1

/-- The factor contributed by a matching edge that crosses the second seam. -/
noncomputable def squareTorusMatchingYSeamFactor (n : ℕ)
    (β : ℂ) (M : SquareTorusOrientationMatching n)
    (q : ZMod (n + 3) × ZMod (n + 3)) : ℂ :=
  if M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true) = 0 ∧
      q.2.val + 1 = n + 3 then β else 1

/-- A matrix entry selected by one matching edge includes precisely its seam
factor. -/
theorem squareTorusTwistedKasteleynMatrix_offsetEntry (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ)
    (q : ZMod (n + 3) × ZMod (n + 3)) (i : Fin 3) :
    squareTorusTwistedKasteleynMatrix n w α β q
        (q + squareTorusFourierOffset n i) =
      (planeOrientationWeight w i : ℂ) *
        (if i = 1 ∧ q.1.val + 1 = n + 3 then α else 1) *
        (if i = 0 ∧ q.2.val + 1 = n + 3 then β else 1) := by
  have h10 : (1 : ZMod (n + 3)) ≠ 0 := by
    intro h
    have hdiv : n + 3 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (n + 3)).mp h
    have hle : n + 3 ≤ 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have h01 : (0 : ZMod (n + 3)) ≠ 1 := Ne.symm h10
  fin_cases i <;>
    simp [squareTorusTwistedKasteleynMatrix, squareTorusFourierOffset,
      planeOrientationWeight, h10, h01]

/-- Every selected entry of a matching in a twisted matrix is its positive
orientation weight times the corresponding boundary factor. -/
theorem squareTorusTwistedKasteleynMatrix_matchingEntry (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ)
    (M : SquareTorusOrientationMatching n)
    (q : ZMod (n + 3) × ZMod (n + 3)) :
    squareTorusTwistedKasteleynMatrix n w α β q
        (squareTorusOrientationMatchingPerm M q) =
      (planeOrientationWeight w
        (M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true)) : ℂ) *
        squareTorusMatchingXSeamFactor n α M q *
        squareTorusMatchingYSeamFactor n β M q := by
  let q' := (squareTorusReflectedCoordinateEquiv n).symm q
  have hperm := squareTorusOrientationMatchingPerm_apply n M q'
  have hq : squareTorusReflectedCoordinateEquiv n q' = q := by simp [q']
  have hperm' : squareTorusOrientationMatchingPerm M q =
      q + squareTorusFourierOffset n (M.val (q', true)) := by
    simpa [hq] using hperm
  rw [hperm']
  simpa [squareTorusMatchingXSeamFactor, squareTorusMatchingYSeamFactor,
    q', hq] using squareTorusTwistedKasteleynMatrix_offsetEntry n w α β q
      (M.val (q', true))

/-- The product of all matching entries in a twisted matrix is the positive
matching weight times the product of its two seam characters. -/
theorem squareTorusTwistedKasteleynMatrix_matchingProduct (n : ℕ)
    (w : LiquidHoneycombWeights) (α β : ℂ)
    (M : SquareTorusOrientationMatching n) :
    (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusTwistedKasteleynMatrix n w α β q
        (squareTorusOrientationMatchingPerm M q)) =
      (squareTorusMatchingWeight w M : ℂ) *
        (∏ q, squareTorusMatchingXSeamFactor n α M q) *
        (∏ q, squareTorusMatchingYSeamFactor n β M q) := by
  classical
  have hweight :
      (∏ q : ZMod (n + 3) × ZMod (n + 3),
        (planeOrientationWeight w
          (M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true) : Fin 3) : ℂ)) =
        (squareTorusMatchingWeight w M : ℂ) := by
    calc
      _ = ∏ q : ZMod (n + 3) × ZMod (n + 3),
          squareTorusKasteleynMatrix n w q (squareTorusOrientationMatchingPerm M q) := by
            apply Finset.prod_congr rfl
            intro q hq
            exact (squareTorusKasteleynMatrix_matchingEntry n w M q).symm
      _ = _ := squareTorusKasteleynMatrix_matchingProduct n w M
  rw [show (∏ q : ZMod (n + 3) × ZMod (n + 3),
      squareTorusTwistedKasteleynMatrix n w α β q
        (squareTorusOrientationMatchingPerm M q)) =
      ∏ q : ZMod (n + 3) × ZMod (n + 3),
        ((planeOrientationWeight w
          (M.val ((squareTorusReflectedCoordinateEquiv n).symm q, true) : Fin 3) : ℂ) *
          squareTorusMatchingXSeamFactor n α M q *
          squareTorusMatchingYSeamFactor n β M q) by
        apply Finset.prod_congr rfl
        intro q hq
        exact squareTorusTwistedKasteleynMatrix_matchingEntry n w α β M q]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [hweight]

end TiltedIsing.Impl.Dimers

end
