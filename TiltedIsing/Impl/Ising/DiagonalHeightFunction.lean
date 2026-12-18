-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSectorIndex
public import TiltedIsing.Impl.Tetris.Charge

import Mathlib.Tactic

/-!
# The diagonal height functional for a matching cylinder

This is the functional `ell(x) = rho dot x` in
the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. The quotient is by the period
lattice of the canonically lifted matching. The estimate uses the coordinate
ℓ¹ distance on the covering lattice, with the uniform Lipschitz constant 1.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- The normalized face density `rho_i = N_i(M)/N_0` of a matching cylinder
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
noncomputable def diagonalFaceDensity (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) : ℝ :=
  (lozengeCount n Θ₁ Θ₂ M i : ℝ) / (torusArea n Θ₁ Θ₂ : ℝ)

/-- The source diagonal height `ell(x) = rho dot x`, defined on every cube
coordinate, including sectors with zero face densities
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
noncomputable def diagonalHeightFunction (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x : ℤ × ℤ × ℤ) : ℝ :=
  diagonalFaceDensity n Θ₁ Θ₂ M 0 * (x.1 : ℝ) +
    diagonalFaceDensity n Θ₁ Θ₂ M 1 * (x.2.1 : ℝ) +
      diagonalFaceDensity n Θ₁ Θ₂ M 2 * (x.2.2 : ℝ)

private theorem diagonalHeightFunction_add (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x y : ℤ × ℤ × ℤ) :
    diagonalHeightFunction n Θ₁ Θ₂ M (x + y) =
      diagonalHeightFunction n Θ₁ Θ₂ M x + diagonalHeightFunction n Θ₁ Θ₂ M y := by
  simp [diagonalHeightFunction, Prod.add_def]
  ring

private theorem diagonalHeightFunction_zsmul (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (k : ℤ)
    (x : ℤ × ℤ × ℤ) :
    diagonalHeightFunction n Θ₁ Θ₂ M (k • x) =
      (k : ℝ) * diagonalHeightFunction n Θ₁ Θ₂ M x := by
  simp [diagonalHeightFunction, Prod.smul_def]
  push_cast
  ring

private theorem diagonalFaceDensity_nonneg (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    0 ≤ diagonalFaceDensity n Θ₁ Θ₂ M i := by
  unfold diagonalFaceDensity
  positivity

private theorem diagonalFaceDensity_le_one (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    diagonalFaceDensity n Θ₁ Θ₂ M i ≤ 1 := by
  unfold diagonalFaceDensity
  have hsum := lozengeCount_sum n Θ₁ Θ₂ M
  have hcount : lozengeCount n Θ₁ Θ₂ M i ≤ torusArea n Θ₁ Θ₂ := by
    have hsingle := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin 3 => lozengeCount n Θ₁ Θ₂ M j)
      (fun j hj => Nat.zero_le _) (Finset.mem_univ i)
    rw [hsum] at hsingle
    simpa using hsingle
  have harea : 0 < (torusArea n Θ₁ Θ₂ : ℝ) := by
    unfold torusArea
    positivity
  exact (div_le_one harea).2 (by exact_mod_cast hcount)

private theorem diagonalHeightFunction_lipschitz (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x y : ℤ × ℤ × ℤ) :
    |diagonalHeightFunction n Θ₁ Θ₂ M x - diagonalHeightFunction n Θ₁ Θ₂ M y| ≤
      |(x.1 - y.1 : ℤ)| + |(x.2.1 - y.2.1 : ℤ)| + |(x.2.2 - y.2.2 : ℤ)| := by
  have hdiff : diagonalHeightFunction n Θ₁ Θ₂ M x - diagonalHeightFunction n Θ₁ Θ₂ M y =
      diagonalFaceDensity n Θ₁ Θ₂ M 0 * ((x.1 - y.1 : ℤ) : ℝ) +
        diagonalFaceDensity n Θ₁ Θ₂ M 1 * ((x.2.1 - y.2.1 : ℤ) : ℝ) +
          diagonalFaceDensity n Θ₁ Θ₂ M 2 * ((x.2.2 - y.2.2 : ℤ) : ℝ) := by
    simp [diagonalHeightFunction]
    push_cast
    ring
  rw [hdiff]
  have hρ0 := diagonalFaceDensity_nonneg n Θ₁ Θ₂ M 0
  have hρ1 := diagonalFaceDensity_le_one n Θ₁ Θ₂ M 0
  have hρ2 := diagonalFaceDensity_nonneg n Θ₁ Θ₂ M 1
  have hρ3 := diagonalFaceDensity_le_one n Θ₁ Θ₂ M 1
  have hρ4 := diagonalFaceDensity_nonneg n Θ₁ Θ₂ M 2
  have hρ5 := diagonalFaceDensity_le_one n Θ₁ Θ₂ M 2
  have hterm0 : |diagonalFaceDensity n Θ₁ Θ₂ M 0| ≤ 1 := by
    rw [abs_of_nonneg hρ0]; exact hρ1
  have hterm1 : |diagonalFaceDensity n Θ₁ Θ₂ M 1| ≤ 1 := by
    rw [abs_of_nonneg hρ2]; exact hρ3
  have hterm2 : |diagonalFaceDensity n Θ₁ Θ₂ M 2| ≤ 1 := by
    rw [abs_of_nonneg hρ4]; exact hρ5
  let a := diagonalFaceDensity n Θ₁ Θ₂ M 0 * ((x.1 - y.1 : ℤ) : ℝ)
  let b := diagonalFaceDensity n Θ₁ Θ₂ M 1 * ((x.2.1 - y.2.1 : ℤ) : ℝ)
  let c := diagonalFaceDensity n Θ₁ Θ₂ M 2 * ((x.2.2 - y.2.2 : ℤ) : ℝ)
  have htri : |a + b + c| ≤ |a| + |b| + |c| := by
    calc
      |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ (|a| + |b|) + |c| := by linarith [abs_add_le a b]
  calc
    |diagonalFaceDensity n Θ₁ Θ₂ M 0 * ((x.1 - y.1 : ℤ) : ℝ) +
        diagonalFaceDensity n Θ₁ Θ₂ M 1 * ((x.2.1 - y.2.1 : ℤ) : ℝ) +
          diagonalFaceDensity n Θ₁ Θ₂ M 2 * ((x.2.2 - y.2.2 : ℤ) : ℝ)|
        ≤ |diagonalFaceDensity n Θ₁ Θ₂ M 0 * ((x.1 - y.1 : ℤ) : ℝ)| +
          |diagonalFaceDensity n Θ₁ Θ₂ M 1 * ((x.2.1 - y.2.1 : ℤ) : ℝ)| +
        |diagonalFaceDensity n Θ₁ Θ₂ M 2 * ((x.2.2 - y.2.2 : ℤ) : ℝ)| := by
          simpa [a, b, c] using htri
    _ ≤ |(x.1 - y.1 : ℤ)| + |(x.2.1 - y.2.1 : ℤ)| +
        |(x.2.2 - y.2.2 : ℤ)| := by
          rw [abs_mul, abs_mul, abs_mul]
          have h0 : |diagonalFaceDensity n Θ₁ Θ₂ M 0| *
              |((x.1 - y.1 : ℤ) : ℝ)| ≤ |(x.1 - y.1 : ℤ)| := by
            simpa only [Int.cast_abs] using
              (mul_le_of_le_one_left (abs_nonneg ((x.1 - y.1 : ℤ) : ℝ)) hterm0)
          have h1 : |diagonalFaceDensity n Θ₁ Θ₂ M 1| *
              |((x.2.1 - y.2.1 : ℤ) : ℝ)| ≤ |(x.2.1 - y.2.1 : ℤ)| := by
            simpa only [Int.cast_abs] using
              (mul_le_of_le_one_left (abs_nonneg ((x.2.1 - y.2.1 : ℤ) : ℝ)) hterm1)
          have h2 : |diagonalFaceDensity n Θ₁ Θ₂ M 2| *
              |((x.2.2 - y.2.2 : ℤ) : ℝ)| ≤ |(x.2.2 - y.2.2 : ℤ)| := by
            simpa only [Int.cast_abs] using
              (mul_le_of_le_one_left (abs_nonneg ((x.2.2 - y.2.2 : ℤ) : ℝ)) hterm2)
          exact add_le_add (add_le_add h0 h1) h2

/-- The diagonal height annihilates the period lattice, descends to its
quotient, equals one in the diagonal direction, and has the uniform
coordinate-ℓ¹ Lipschitz bound 1 (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

## `diagonal_height_function_node`

```lean
theorem diagonal_height_function_node (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
    (∀ v : matchingPeriodLattice P, diagonalHeightFunction n Θ₁ Θ₂ M v.val = 0) ∧
    (∃ f : (ℤ × ℤ × ℤ) ⧸ matchingPeriodLattice P → ℝ,
      ∀ x, f (QuotientAddGroup.mk x) = diagonalHeightFunction n Θ₁ Θ₂ M x) ∧
    diagonalHeightFunction n Θ₁ Θ₂ M (1, 1, 1) = 1 ∧
    ∀ x y, |diagonalHeightFunction n Θ₁ Θ₂ M x -
      diagonalHeightFunction n Θ₁ Θ₂ M y| ≤
        |(x.1 - y.1 : ℤ)| + |(x.2.1 - y.2.1 : ℤ)| + |(x.2.2 - y.2.2 : ℤ)|
```

- Matching cylinder and face densities `N_i(M)/N_0`: parameters `n, Θ₁, Θ₂, M` and the definition `diagonalFaceDensity`.
- Period lattice `Γ_M`: the first conjunct, quantified over `matchingPeriodLattice P`.
- Descent of `ell` to the quotient: the existential function and its representative equation.
- `ell(d)=1`, `d=(1,1,1)`: the third conjunct.
- Uniform Lipschitz bound including zero-density sectors: the final inequality, with constant 1 independent of the matching.
-/
theorem diagonal_height_function_node (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
    (∀ v : matchingPeriodLattice P, diagonalHeightFunction n Θ₁ Θ₂ M v.val = 0) ∧
    (∃ f : (ℤ × ℤ × ℤ) ⧸ matchingPeriodLattice P → ℝ,
      ∀ x, f (QuotientAddGroup.mk x) = diagonalHeightFunction n Θ₁ Θ₂ M x) ∧
    diagonalHeightFunction n Θ₁ Θ₂ M (1, 1, 1) = 1 ∧
    ∀ x y, |diagonalHeightFunction n Θ₁ Θ₂ M x -
      diagonalHeightFunction n Θ₁ Θ₂ M y| ≤
        |(x.1 - y.1 : ℤ)| + |(x.2.1 - y.2.1 : ℤ)| + |(x.2.2 - y.2.2 : ℤ)| := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  have hsumN := lozengeCount_sum n Θ₁ Θ₂ M
  have harea : 0 < (torusArea n Θ₁ Θ₂ : ℝ) := by
    unfold torusArea
    positivity
  have hsumReal : (∑ i : Fin 3, (lozengeCount n Θ₁ Θ₂ M i : ℝ)) =
      (torusArea n Θ₁ Θ₂ : ℝ) := by
    exact_mod_cast hsumN
  have hminor (i : Fin 3) :
      matchingPeriodMinor n Θ₁ Θ₂ P i = (lozengeCount n Θ₁ Θ₂ M i : ℤ) :=
    matchingPeriodMinor_eq_lozengeCount n Θ₁ Θ₂ M i
  let t₁ : diagonalLattice n Θ₁ Θ₂ :=
    (diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1, 0)
  let t₂ : diagonalLattice n Θ₁ Θ₂ :=
    (diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0, 1)
  let u := matchingPeriodHom P t₁
  let v := matchingPeriodHom P t₂
  have hminor0 : u.2.1 * v.2.2 - u.2.2 * v.2.1 =
      (lozengeCount n Θ₁ Θ₂ M 0 : ℤ) := by
    simpa [matchingPeriodMinor, matchingSectorPeriods, sectorProjection, u, v, t₁, t₂]
      using hminor 0
  have hminor1 : u.2.2 * v.1 - u.1 * v.2.2 =
      (lozengeCount n Θ₁ Θ₂ M 1 : ℤ) := by
    simpa [matchingPeriodMinor, matchingSectorPeriods, sectorProjection, u, v, t₁, t₂]
      using hminor 1
  have hminor2 : u.1 * v.2.1 - u.2.1 * v.1 =
      (lozengeCount n Θ₁ Θ₂ M 2 : ℤ) := by
    simpa [matchingPeriodMinor, matchingSectorPeriods, sectorProjection, u, v, t₁, t₂]
      using hminor 2
  have hu0 : diagonalHeightFunction n Θ₁ Θ₂ M u = 0 := by
    unfold diagonalHeightFunction diagonalFaceDensity
    have h0 : ((lozengeCount n Θ₁ Θ₂ M 0 : ℝ)) =
        (u.2.1 : ℝ) * (v.2.2 : ℝ) - (u.2.2 : ℝ) * (v.2.1 : ℝ) := by
      exact_mod_cast hminor0.symm
    have h1 : ((lozengeCount n Θ₁ Θ₂ M 1 : ℝ)) =
        (u.2.2 : ℝ) * (v.1 : ℝ) - (u.1 : ℝ) * (v.2.2 : ℝ) := by
      exact_mod_cast hminor1.symm
    have h2 : ((lozengeCount n Θ₁ Θ₂ M 2 : ℝ)) =
        (u.1 : ℝ) * (v.2.1 : ℝ) - (u.2.1 : ℝ) * (v.1 : ℝ) := by
      exact_mod_cast hminor2.symm
    field_simp [ne_of_gt harea]
    rw [h0, h1, h2]
    ring
  have hv0 : diagonalHeightFunction n Θ₁ Θ₂ M v = 0 := by
    unfold diagonalHeightFunction diagonalFaceDensity
    have h0 : ((lozengeCount n Θ₁ Θ₂ M 0 : ℝ)) =
        (u.2.1 : ℝ) * (v.2.2 : ℝ) - (u.2.2 : ℝ) * (v.2.1 : ℝ) := by
      exact_mod_cast hminor0.symm
    have h1 : ((lozengeCount n Θ₁ Θ₂ M 1 : ℝ)) =
        (u.2.2 : ℝ) * (v.1 : ℝ) - (u.1 : ℝ) * (v.2.2 : ℝ) := by
      exact_mod_cast hminor1.symm
    have h2 : ((lozengeCount n Θ₁ Θ₂ M 2 : ℝ)) =
        (u.1 : ℝ) * (v.2.1 : ℝ) - (u.2.1 : ℝ) * (v.1 : ℝ) := by
      exact_mod_cast hminor2.symm
    field_simp [ne_of_gt harea]
    rw [h0, h1, h2]
    ring
  have hperiod : ∀ q : diagonalLattice n Θ₁ Θ₂,
      diagonalHeightFunction n Θ₁ Θ₂ M (matchingPeriodHom P q) = 0 := by
    intro q
    obtain ⟨p, hp⟩ := q.property
    have hpdecomp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
      ext <;> simp
    have hq : q = (diagonalPeriods n Θ₁ Θ₂).rangeRestrict p := by
      apply Subtype.ext
      change q.val = _
      exact hp.symm
    rw [hq, hpdecomp]
    simp only [map_add, map_zsmul]
    rw [diagonalHeightFunction_add, diagonalHeightFunction_zsmul,
      diagonalHeightFunction_zsmul, hu0, hv0]
    simp
  have hvanish : ∀ w : matchingPeriodLattice P,
      diagonalHeightFunction n Θ₁ Θ₂ M w.val = 0 := by
    intro w
    rcases w.property with ⟨q, hq⟩
    rw [← hq]
    exact hperiod q
  have hdescend : ∃ f : (ℤ × ℤ × ℤ) ⧸ matchingPeriodLattice P → ℝ,
      ∀ x, f (QuotientAddGroup.mk x) = diagonalHeightFunction n Θ₁ Θ₂ M x := by
    let f : (ℤ × ℤ × ℤ) ⧸ matchingPeriodLattice P → ℝ := fun q =>
      diagonalHeightFunction n Θ₁ Θ₂ M (QuotientAddGroup.mk_surjective q).choose
    refine ⟨f, ?_⟩
    intro x
    dsimp [f]
    let qx : (ℤ × ℤ × ℤ) ⧸ matchingPeriodLattice P := QuotientAddGroup.mk x
    let r := (QuotientAddGroup.mk_surjective qx).choose
    have hr : QuotientAddGroup.mk r = qx :=
      (QuotientAddGroup.mk_surjective qx).choose_spec
    have hmem : r - x ∈ matchingPeriodLattice P :=
      QuotientAddGroup.eq_iff_sub_mem.mp hr
    have hdiff : diagonalHeightFunction n Θ₁ Θ₂ M r -
        diagonalHeightFunction n Θ₁ Θ₂ M x = 0 := by
      have hmem' := hvanish ⟨r - x, hmem⟩
      change diagonalHeightFunction n Θ₁ Θ₂ M (r - x) = 0 at hmem'
      have hsub : r = (r - x) + x := by abel
      calc
        diagonalHeightFunction n Θ₁ Θ₂ M r - diagonalHeightFunction n Θ₁ Θ₂ M x =
            diagonalHeightFunction n Θ₁ Θ₂ M ((r - x) + x) -
              diagonalHeightFunction n Θ₁ Θ₂ M x :=
                congrArg (fun z : ℤ × ℤ × ℤ =>
                  diagonalHeightFunction n Θ₁ Θ₂ M z -
                    diagonalHeightFunction n Θ₁ Θ₂ M x) hsub
        _ = (diagonalHeightFunction n Θ₁ Θ₂ M (r - x) +
            diagonalHeightFunction n Θ₁ Θ₂ M x) -
              diagonalHeightFunction n Θ₁ Θ₂ M x := by
                rw [diagonalHeightFunction_add]
        _ = 0 := by rw [hmem']; ring
    exact sub_eq_zero.mp hdiff
  have hdiag : diagonalHeightFunction n Θ₁ Θ₂ M (1, 1, 1) = 1 := by
    have hsumExpanded :
        (lozengeCount n Θ₁ Θ₂ M 0 : ℝ) +
          ((lozengeCount n Θ₁ Θ₂ M 1 : ℝ) +
            (lozengeCount n Θ₁ Θ₂ M 2 : ℝ)) = (torusArea n Θ₁ Θ₂ : ℝ) := by
      simpa only [Fin.sum_univ_succ, Fin.isValue, Fin.val_zero, Fin.val_succ,
        Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Fin.sum_univ_zero, add_zero] using hsumReal
    have hratio :
        (lozengeCount n Θ₁ Θ₂ M 0 : ℝ) / (torusArea n Θ₁ Θ₂ : ℝ) +
          (lozengeCount n Θ₁ Θ₂ M 1 : ℝ) / (torusArea n Θ₁ Θ₂ : ℝ) +
            (lozengeCount n Θ₁ Θ₂ M 2 : ℝ) / (torusArea n Θ₁ Θ₂ : ℝ) = 1 := by
      calc
        _ = ((lozengeCount n Θ₁ Θ₂ M 0 : ℝ) +
            ((lozengeCount n Θ₁ Θ₂ M 1 : ℝ) +
              (lozengeCount n Θ₁ Θ₂ M 2 : ℝ))) / (torusArea n Θ₁ Θ₂ : ℝ) := by
                field_simp [ne_of_gt harea]
                ring
        _ = 1 := by rw [hsumExpanded, div_self (ne_of_gt harea)]
    simpa [diagonalHeightFunction, diagonalFaceDensity] using hratio
  exact ⟨hvanish, hdescend, hdiag,
    diagonalHeightFunction_lipschitz n Θ₁ Θ₂ M⟩

end TiltedIsing.Impl.Ising

end
