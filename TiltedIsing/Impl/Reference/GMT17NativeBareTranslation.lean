-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTranslation
public import TiltedIsing.Impl.Reference.GMT17NativeWindingTranslation
import Mathlib.Tactic

/-! # Twisted translation invariance of the bare action

Ordinary contours are reindexed by translating both coordinates of their
starting site. Full contours are reindexed only along the parallel bonds.
Their transverse start may be changed inside the exterior vertex. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

private theorem reduceSite_add (n : ℕ) (x t : Position) :
    reduceSite n (x + t) = reduceSite n x + reduceSite n t := by
  exact Prod.ext (Int.cast_add x.1 t.1) (Int.cast_add x.2 t.2)

private theorem translateVertex_of_periodic {A : Type*} (n : ℕ) (f : Position → A)
    (h : ∀ x q, f (x + periodDisplacement n q) = f x) (x : Site n) (t : Position) :
    f (liftSite x + t) = f (liftSite (x + reduceSite n t)) := by
  let y := liftSite x + t
  have hred : reduceSite n y = x + reduceSite n t := by
    rw [show y = liftSite x + t from rfl, reduceSite_add, reduceSite_lift]
  have hrep := liftSite_reduce_add_period n y
  change f y = _
  rw [← hred, ← h (liftSite (reduceSite n y)) (y.1 / (side n : ℤ), y.2 / (side n : ℤ)), hrep]

theorem contourVertex_zsmul_transverse_full (n : ℕ) (v : ℝ) (dir : Bool)
    (x : Position) (m : ℤ) :
    contourVertex n v dir (side n) (x + m • transverseDirection dir) =
      contourVertex n v dir (side n) x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_zsmul, one_zsmul, ← add_assoc, contourVertex_add_transverse_full, ih]
  | pred m ih =>
    have h := contourVertex_add_transverse_full n v dir
      (x + (-(m : ℤ) - 1) • transverseDirection dir)
    have hx : (x + (-(m : ℤ) - 1) • transverseDirection dir) + transverseDirection dir =
        x + (-(m : ℤ)) • transverseDirection dir := by
      rw [sub_zsmul, one_zsmul]
      abel
    rw [hx, ih] at h
    exact h.symm

private def parallelShift (dir : Bool) (t : Position) : Position :=
  if dir then (t.1, 0) else (0, t.2)

private theorem contourVertex_full_parallelShift (n : ℕ) (v : ℝ) (dir : Bool) (x t : Position) :
    contourVertex n v dir (side n) (x + t) =
      contourVertex n v dir (side n) (x + parallelShift dir t) := by
  have ht : t = parallelShift dir t + (if dir then t.2 else t.1) • transverseDirection dir := by
    cases dir <;> ext <;> simp [parallelShift, transverseDirection, bondDirection, e₁, e₂]
  calc
    _ = contourVertex n v dir (side n)
        ((x + parallelShift dir t) + (if dir then t.2 else t.1) • transverseDirection dir) := by
          rw [add_assoc, ← ht]
    _ = _ := contourVertex_zsmul_transverse_full _ _ _ _ _

private theorem countContour_add_parallelShift (n : ℕ) (dir : Bool) (k : ℕ)
    (x : Site n) (t : Position) :
    countContour dir k (x + reduceSite n (parallelShift dir t)) ↔ countContour dir k x := by
  cases dir <;> simp [countContour, reduceSite, parallelShift]

private theorem translateSlow_sum_plaquette (n : ℕ) (t : Position) :
    translateSlow n t (∑ x : Site n, plaquetteVertex n (liftSite x)) =
      ∑ x : Site n, plaquetteVertex n (liftSite x) := by
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.addRight (reduceSite n t)) _ _ ?_
  intro x
  rw [translateSlow_plaquetteVertex]
  exact translateVertex_of_periodic n (plaquetteVertex n) (plaquetteVertex_add_period n) x t

private theorem translateSlow_sum_contour (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ)
    (hk : k ≤ side n) (t : Position) :
    (∑ x : Site n, translateSlow n t
        (if countContour dir k x then contourVertex n v dir k (liftSite x) else 0)) =
      ∑ x : Site n, if countContour dir k x then contourVertex n v dir k (liftSite x) else 0 := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · refine Fintype.sum_equiv (Equiv.addRight (reduceSite n t)) _ _ ?_
    intro x
    have hcount (y : Site n) : countContour dir k y := Or.inl hlt
    simp only [hcount, ite_true, translateSlow_contourVertex, Equiv.coe_addRight]
    exact translateVertex_of_periodic n (contourVertex n v dir k)
      (contourVertex_add_period n v dir k) x t
  · refine Fintype.sum_equiv (Equiv.addRight (reduceSite n (parallelShift dir t))) _ _ ?_
    intro x
    simp only [Equiv.coe_addRight, countContour_add_parallelShift]
    split_ifs
    · rw [translateSlow_contourVertex, contourVertex_full_parallelShift n v dir]
      exact translateVertex_of_periodic n (contourVertex n v dir (side n))
        (contourVertex_add_period n v dir (side n)) x (parallelShift dir t)
    · exact map_zero _

/-- The full periodic bare interaction is invariant under the actual twisted
translation of the Majorana generators, including winding rows. -/
theorem translateSlow_barePotential (n : ℕ) (v : ℝ) (t : Position) :
    translateSlow n t (barePotential n v) = barePotential n v := by
  rw [barePotential, map_add, map_smul, translateSlow_sum_plaquette]
  congr 1
  simp only [bareHigher, map_sum]
  apply Finset.sum_congr rfl
  intro dir _
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro k hk
  exact translateSlow_sum_contour n v dir k (Finset.mem_Icc.mp hk).2 t

end TiltedIsing.Impl.Reference.GMT17Native
