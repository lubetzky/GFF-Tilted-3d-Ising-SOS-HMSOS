-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourPositions
import all TiltedIsing.Impl.Reference.GMT17NativeCovariancePeriods
import Mathlib.Tactic

/-! # Translation of surviving bare fields on the conserving torus -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem positionCharacter_add_momentum (p q : Momentum) (x : Position) :
    positionCharacter (p + q) x = positionCharacter p x * positionCharacter q x := by
  simp only [positionCharacter, ← Complex.exp_add, Prod.fst_add, Prod.snd_add,
    Complex.ofReal_add, Complex.ofReal_mul]
  congr 1
  ring

private theorem positionCharacter_sum_momenta {n : ℕ} (k : Fin n → Momentum) (x : Position) :
    positionCharacter (∑ i, k i) x = ∏ i, positionCharacter (k i) x := by
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp [positionCharacter]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, positionCharacter_add_momentum, ih]

private theorem positionCharacter_reciprocal (m x : Position) :
    positionCharacter (2 * Real.pi * (m.1 : ℝ), 2 * Real.pi * (m.2 : ℝ)) x = 1 := by
  unfold positionCharacter
  let d : ℤ := m.1 * x.1 + m.2 * x.2
  have h :
      (((2 * Real.pi * (m.1 : ℝ) * (x.1 : ℝ) +
        2 * Real.pi * (m.2 : ℝ) * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
    dsimp [d]
    push_cast
    ring
  rw [h, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem wrapMomentum_residual (p : Momentum) :
    ∃ m : Position, p - wrapMomentum p =
      (2 * Real.pi * (m.1 : ℝ), 2 * Real.pi * (m.2 : ℝ)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨(toIocDiv hp (-Real.pi) p.1, toIocDiv hp (-Real.pi) p.2), Prod.ext ?_ ?_⟩
  all_goals
    simp only [wrapMomentum, toIocMod, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel,
      zsmul_eq_mul, mul_comm]

/-- On the periodic conserving surface of (6.17), p. 49, the common
translation character including the Fermi phases of (6.5), pp. 46–47,
is one. -/
theorem torusConserving_translationFactor {n : ℕ} (c : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) (x : Position) :
    (∏ i, fermiPhase (c i) x * positionCharacter (-torusConservingMomenta c p i) x) = 1 := by
  let P : Momentum := (∑ i, fermiPoint (c i)) - ∑ i, p i
  have htotal : (∑ i, (fermiPoint (c i) - torusConservingMomenta c p i)) = P - wrapMomentum P := by
    rw [Finset.sum_sub_distrib]
    have hs : (∑ i, torusConservingMomenta c p i) = wrapMomentum P + ∑ i, p i := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [hs]
    dsimp [P]
    abel
  simp only [fermiPhase, ← positionCharacter_add_momentum, ← sub_eq_add_neg]
  rw [← positionCharacter_sum_momenta, htotal]
  obtain ⟨m, hm⟩ := wrapMomentum_residual P
  rw [hm, positionCharacter_reciprocal]

/-- The first vertex's anchoring and the first retained leg's anchoring
give the same bare exterior factor on conserving probes in (6.17),
p. 49. This is independent of which bare slots are retained. -/
theorem bareWordSymbol_torus_translate {n : ℕ} (c : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) (u : Position) (x : Fin (n + 1) → Position) :
    wordSymbol (fun i => bareFieldAt (u + x i)) c (torusConservingMomenta c p) =
      wordSymbol (fun i => bareFieldAt (x i)) c (torusConservingMomenta c p) := by
  let k := torusConservingMomenta c p
  let v (t : Fin (n + 1)) := fermiPhase (c t) u * positionCharacter (-k t) u
  let M := Matrix.of fun i t => fieldSymbol (c t) (k t) (bareFieldAt (x i))
  have hm : (Matrix.of fun i t => fieldSymbol (c t) (k t) (bareFieldAt (u + x i))) =
      Matrix.of fun i t => v t * M i t := by
    ext i t
    simp only [Matrix.of_apply, fieldSymbol_bareFieldAt, fermiPhase_add, positionCharacter_add, v, M]
    ring
  change (Matrix.of fun i t => fieldSymbol (c t) (k t) (bareFieldAt (u + x i))).det = M.det
  rw [hm, Matrix.det_mul_row, torusConserving_translationFactor c p u, one_mul]

/-- The endpoint placements of a top GN shell are indexed by one
relative displacement for each vertex after the first. These are the
coordinates used in `planeTopRelativeContourEquiv`. -/
def topPlacementEquiv {s : ℕ} (endpoints : Fin (s + 1) → BareEndpoint) :
    ShellTree.Positions 0 ⟨s, endpoints⟩ ≃ (Fin s → Position) where
  toFun p i := (p.2 i).1
  invFun t := ((), fun i => (t i, ()))
  left_inv p := by
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · funext i
      exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The finite Fourier determinant of a top selection can be evaluated
at the lattice displacements rooted at the first retained field.
The conserving delta in (6.17), p. 49, accounts for the shift. -/
theorem topExternalWord_eq_rooted {s n : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) (t : Fin s → Position)
    (selected : Fin (n + 1) ↪ PlaneSlot degree) (c : Fin (n + 1) → Fin 4)
    (p : FreeMomenta n) :
    let sites := fun b : PlaneSlot degree => Fin.cases 0 t b.1 + offset b
    wordSymbol (fun i => bareFieldAt (sites (selected i))) c (torusConservingMomenta c p) =
      wordSymbol (fun i => bareFieldAt
        (planeTopRelativePositions offset (selected 0) t (selected i))) c
        (torusConservingMomenta c p) := by
  intro sites
  have he : (fun i => bareFieldAt (planeTopRelativePositions offset (selected 0) t (selected i))) =
      fun i => bareFieldAt (-sites (selected 0) + sites (selected i)) := by
    funext i
    simp only [sites, planeTopRelativePositions, sub_eq_add_neg, add_comm]
  rw [he, bareWordSymbol_torus_translate]

/-- Rooting a top selection at the first retained field preserves
every line in the entire truncated Pfaffian (6.59), p. 59. -/
theorem topConnectedPfaffian_eq_rooted {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (offset : PlaneSlot degree → Position) (t : Fin s → Position)
    (root : PlaneSlot degree) (fast : List (PlaneSlot degree)) :
    let sites := fun b : PlaneSlot degree => Fin.cases 0 t b.1 + offset b
    planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast (fun b => bareFieldAt (sites b)) =
    planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast
      (fun b => bareFieldAt (planeTopRelativePositions offset root t b)) := by
  intro sites
  have he (b c : PlaneSlot degree) :
      sites b - sites c =
        planeTopRelativePositions offset root t b - planeTopRelativePositions offset root t c := by
    simp only [sites, planeTopRelativePositions]
    abel
  unfold planeGroupedConnectedPfaffian
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  apply congrArg (fun line => planePfaffian line fast.length fast)
  funext b c
  simp only [covariance_bareFieldAt, he b c]

end TiltedIsing.Impl.Reference.GMT17Printed
