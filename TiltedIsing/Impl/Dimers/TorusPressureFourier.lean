-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressure

import Mathlib.Data.ZMod.Basic

/-!
# Fourier coordinates for the square honeycomb torus

The square torus is the quotient by the kernel of the residue map in
`SquareTorusResidue`. This module records its explicit Fourier index set and
cardinality, used by the twisted determinant construction for §5.1 [`sec:fat-determinant`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG

/-- The residue map of the square torus is onto the product of its two cyclic
coordinate groups. -/
theorem squareTorusResidue_surjective (n : ℕ) :
    Function.Surjective (squareTorusResidue n) := by
  intro x
  rcases x with ⟨x, y⟩
  obtain ⟨p, hp⟩ := ZMod.intCast_surjective x
  obtain ⟨q, hq⟩ := ZMod.intCast_surjective y
  refine ⟨(p, q), ?_⟩
  ext <;> simp [squareTorusResidue, hp, hq]

/-- The range of the residue map, with its canonical identification with the
whole pair of cyclic coordinates. -/
noncomputable def squareTorusResidueRangeEquiv (n : ℕ) :
    (squareTorusResidue n).range ≃ ZMod (n + 3) × ZMod (n + 3) where
  toFun x := x.1
  invFun x := by
    let p := Classical.choose (squareTorusResidue_surjective n x)
    exact ⟨x, ⟨p, Classical.choose_spec (squareTorusResidue_surjective n x)⟩⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := rfl

/-- Fourier coordinates on quotient black vertices of the square torus. -/
noncomputable def squareTorusCoordinateEquiv (n : ℕ) :
    (HexCoord ⧸ squareHoneycombPeriod n) ≃ ZMod (n + 3) × ZMod (n + 3) :=
  (QuotientAddGroup.quotientKerEquivRange (squareTorusResidue n)).toEquiv.trans
    (squareTorusResidueRangeEquiv n)

@[simp] theorem squareTorusCoordinateEquiv_mk (n : ℕ) (p : HexCoord) :
    squareTorusCoordinateEquiv n (QuotientAddGroup.mk p) =
      ((p.1 : ZMod (n + 3)), (p.2 : ZMod (n + 3))) := by
  change squareTorusResidueRangeEquiv n
    ⟨squareTorusResidue n p, ⟨p, rfl⟩⟩ = _
  rfl

/-- The square torus has `(n + 3)^2` black vertices, hence the same number
of Fourier modes. -/
theorem squareTorusCoordinate_card (n : ℕ) :
    Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) = (n + 3) ^ 2 := by
  letI := squareHoneycombTorusFintype n
  calc
    Fintype.card (HexCoord ⧸ squareHoneycombPeriod n) =
        Fintype.card (ZMod (n + 3) × ZMod (n + 3)) :=
      Fintype.card_congr (squareTorusCoordinateEquiv n)
    _ = (n + 3) ^ 2 := by simp [ZMod.card, pow_two]

/-- The reflected Fourier offsets of the three black-to-white honeycomb edges.
They give the source symbol `a + b z + c u` (§5.1 [`sec:fat-determinant`]). -/
def squareTorusFourierOffset (n : ℕ) (i : Fin 3) :
    ZMod (n + 3) × ZMod (n + 3) :=
  ![(0, 1), (1, 0), (0, 0)] i

/-- The periodic Kasteleyn matrix in reflected residue coordinates. Its three
diagonals carry the edge weights `a`, `b`, and `c`. -/
noncomputable def squareTorusKasteleynMatrix (n : ℕ) (w : LiquidHoneycombWeights) :
    Matrix (ZMod (n + 3) × ZMod (n + 3))
      (ZMod (n + 3) × ZMod (n + 3)) ℂ := fun q r =>
  (if r = q then (w.a : ℂ) else 0) +
    (if r = q + (1, 0) then (w.b : ℂ) else 0) +
    (if r = q + (0, 1) then (w.c : ℂ) else 0)

/-- A Fourier character on the two residue coordinates. -/
def squareTorusFourierMode (n : ℕ) (z u : ℂ)
    (q : ZMod (n + 3) × ZMod (n + 3)) : ℂ :=
  z ^ q.1.val * u ^ q.2.val

private theorem complex_pow_zmod_add_one {m : ℕ} [NeZero m] [Fact (1 < m)] (z : ℂ)
    (hz : z ^ m = 1) (q : ZMod m) :
    z ^ (q + 1).val = z * z ^ q.val := by
  rw [ZMod.val_add, ZMod.val_one]
  by_cases h : q.val + 1 = m
  · rw [h, Nat.mod_self]
    calc
      z ^ 0 = 1 := by simp
      _ = z ^ m := hz.symm
      _ = z ^ (q.val + 1) := by rw [h]
      _ = z * z ^ q.val := by rw [pow_succ]; ring
  · have hle : q.val + 1 ≤ m := Nat.succ_le_of_lt q.val_lt
    have hlt : q.val + 1 < m := Nat.lt_of_le_of_ne hle h
    rw [Nat.mod_eq_of_lt hlt, pow_succ]
    ring

private theorem squareTorusFourierMode_shift₁ (n : ℕ) (z u : ℂ)
    (hz : z ^ (n + 3) = 1) (q : ZMod (n + 3) × ZMod (n + 3)) :
    squareTorusFourierMode n z u (q + (1, 0)) =
      z * squareTorusFourierMode n z u q := by
  letI : Fact (1 < n + 3) := ⟨by omega⟩
  simp only [squareTorusFourierMode, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add]
  rw [complex_pow_zmod_add_one z hz q.1]
  ring

private theorem squareTorusFourierMode_shift₂ (n : ℕ) (z u : ℂ)
    (hu : u ^ (n + 3) = 1) (q : ZMod (n + 3) × ZMod (n + 3)) :
    squareTorusFourierMode n z u (q + (0, 1)) =
      u * squareTorusFourierMode n z u q := by
  letI : Fact (1 < n + 3) := ⟨by omega⟩
  simp only [squareTorusFourierMode, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add]
  rw [complex_pow_zmod_add_one u hu q.2]
  ring

/-- The periodic Kasteleyn matrix has the honeycomb symbol as its Fourier
eigenvalue at every pair of periodic roots of unity. The twisted version uses
the corresponding antiperiodic roots. -/
theorem squareTorusKasteleynMatrix_fourierEigenvalue (n : ℕ)
    (w : LiquidHoneycombWeights) (z u : ℂ)
    (hz : z ^ (n + 3) = 1) (hu : u ^ (n + 3) = 1) :
    Matrix.mulVec (squareTorusKasteleynMatrix n w)
        (squareTorusFourierMode n z u) =
      fun q => (w.a : ℂ) * squareTorusFourierMode n z u q +
        (w.b : ℂ) * z * squareTorusFourierMode n z u q +
        (w.c : ℂ) * u * squareTorusFourierMode n z u q := by
  classical
  letI : Fact (1 < n + 3) := ⟨by omega⟩
  funext q
  rw [Matrix.mulVec_apply_eq_sum]
  simp_rw [squareTorusKasteleynMatrix, add_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [squareTorusFourierMode_shift₁ n z u hz q,
    squareTorusFourierMode_shift₂ n z u hu q]
  simp only [Finset.mem_univ, ite_true]
  ring

end TiltedIsing.Impl.Dimers

end
