-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.DotArrow
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Group.Int

/-! # The reference cube over a diagonal site (the encoder, step two)

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the proof of Theorem 6.3 [`thm:interface-gff-complete`]; cf. "By `lem:positive-density-proper-lift`, finitely many physical reference faces are found in an almost surely finite diagonal patch" in the proof of `lem:physical-reconstruction`), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].  The joint-limit carrier stores, at a
diagonal site `x ∈ ℤ²`, cube coordinates of changed cubes as offsets from a reference cube over `x`
(see `Transfer/InterfaceJointCarrier.lean`).  The reference cube over `x` is the highest occupied
cube of the monotone reference `φ` on the diagonal fibre `{x + k(1,1,1)}`: since `φ` is antitone in
every coordinate direction, the occupied cubes of the fibre form a down-set, and the top of that
down-set is the cube whose upper face is the reference surface over `x`.

The supremum is taken in `ℤ`, so the value off the occupied locus (an empty or unbounded-above fibre,
which does not occur for the monotone surfaces of the source, `matchingSurface_diagonal_ends`) is the
default `sSup ∅ = 0`; the covariance statement `referenceCube_add_period` holds without any
hypothesis on the fibre.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris

noncomputable section

/-- The cube of the diagonal fibre over the site `x` at parameter `k`: `(x₁+k, x₂+k, k)`, whose
diagonal projection is `x`. -/
def diagonalFibrePoint (x : ℤ × ℤ) (k : ℤ) : Cube := (x.1 + k, x.2 + k, k)

theorem diagProj_diagonalFibrePoint (x : ℤ × ℤ) (k : ℤ) :
    diagProj (diagonalFibrePoint x k) = x := by
  simp [diagProj, diagonalFibrePoint]

/-- The parameters of the occupied cubes of the diagonal fibre over `x` in the spin field `φ`
(a cube is occupied when its spin is `true`). -/
def referenceOccupiedParams (φ : Cube → Bool) (x : ℤ × ℤ) : Set ℤ :=
  {k | φ (diagonalFibrePoint x k) = true}

/-- The parameter of the highest occupied cube of the diagonal fibre over `x`. -/
def referenceCubeParam (φ : Cube → Bool) (x : ℤ × ℤ) : ℤ :=
  sSup (referenceOccupiedParams φ x)

/-- The reference cube over the site `x`: the highest occupied cube of `φ` on the diagonal fibre
over `x` (source: the proof of Theorem 6.3 [`thm:interface-gff-complete`], §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def referenceCube (φ : Cube → Bool) (x : ℤ × ℤ) : Cube :=
  diagonalFibrePoint x (referenceCubeParam φ x)

theorem diagProj_referenceCube (φ : Cube → Bool) (x : ℤ × ℤ) :
    diagProj (referenceCube φ x) = x :=
  diagProj_diagonalFibrePoint x _

/-- The reference cube is occupied as soon as the fibre has an occupied cube and is bounded above. -/
theorem referenceCube_occupied (φ : Cube → Bool) (x : ℤ × ℤ)
    (hne : (referenceOccupiedParams φ x).Nonempty) (hbdd : BddAbove (referenceOccupiedParams φ x)) :
    φ (referenceCube φ x) = true :=
  Int.csSup_mem hne hbdd

/-- No cube of the fibre above the reference cube is occupied (the fibre is bounded above). -/
theorem not_occupied_of_gt_referenceCubeParam (φ : Cube → Bool) (x : ℤ × ℤ)
    (hbdd : BddAbove (referenceOccupiedParams φ x)) {k : ℤ} (hk : referenceCubeParam φ x < k) :
    φ (diagonalFibrePoint x k) = false := by
  by_contra h
  have hmem : k ∈ referenceOccupiedParams φ x := by
    show φ _ = true
    simpa using h
  exact absurd (le_csSup hbdd hmem) (not_le.mpr hk)

/-- The fibre over the shifted site is the shifted fibre. -/
theorem diagonalFibrePoint_add_diagProj (x : ℤ × ℤ) (t : Cube) (k : ℤ) :
    diagonalFibrePoint (x + diagProj t) (k + t.2.2) = diagonalFibrePoint x k + t := by
  obtain ⟨a, b, c⟩ := t
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [diagonalFibrePoint, diagProj] <;> ring

/-- Occupied parameters over the shifted site, for a spin field with period `t`: the occupied
parameters over `x` shifted by the vertical component of `t`. -/
theorem referenceOccupiedParams_add_period (φ : Cube → Bool) (t : Cube)
    (hφ : ∀ c, φ (c + t) = φ c) (x : ℤ × ℤ) :
    referenceOccupiedParams φ (x + diagProj t) =
      (fun k => k + t.2.2) '' referenceOccupiedParams φ x := by
  ext k
  simp only [referenceOccupiedParams, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hk
    refine ⟨k - t.2.2, ?_, by ring⟩
    have e := diagonalFibrePoint_add_diagProj x t (k - t.2.2)
    rw [sub_add_cancel] at e
    rw [← hφ, ← e]
    exact hk
  · rintro ⟨j, hj, rfl⟩
    rw [diagonalFibrePoint_add_diagProj, hφ]
    exact hj

/-- Covariance of the reference cube: for a period `t` of the reference, shifting the site by
`diagProj t` shifts the reference cube by `t`, at every site whose fibre has an occupied cube and is
bounded above (the occupied locus; off it the value is the default `sSup ∅ = 0`). -/
theorem referenceCube_add_period (φ : Cube → Bool) (t : Cube) (hφ : ∀ c, φ (c + t) = φ c)
    (x : ℤ × ℤ) (hne : (referenceOccupiedParams φ x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams φ x)) :
    referenceCube φ (x + diagProj t) = referenceCube φ x + t := by
  have hparam : referenceCubeParam φ (x + diagProj t) = referenceCubeParam φ x + t.2.2 := by
    unfold referenceCubeParam
    rw [referenceOccupiedParams_add_period φ t hφ x]
    have hbdd' : BddAbove ((fun k => k + t.2.2) '' referenceOccupiedParams φ x) :=
      ⟨sSup (referenceOccupiedParams φ x) + t.2.2, by
        rintro _ ⟨j, hj, rfl⟩
        exact add_le_add_left (le_csSup hbdd hj) _⟩
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨j, hj, rfl⟩
      exact add_le_add_left (le_csSup hbdd hj) _
    · have hm : sSup (referenceOccupiedParams φ x) ∈ referenceOccupiedParams φ x :=
        Int.csSup_mem hne hbdd
      exact le_csSup hbdd' ⟨_, hm, rfl⟩
  unfold referenceCube
  rw [hparam, diagonalFibrePoint_add_diagProj]

end

end TiltedIsing.Impl.Interface

end
