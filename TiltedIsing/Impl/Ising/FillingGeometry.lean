-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.DiagonalHeightFunction
public import TiltedIsing.Impl.Ising.ContourGas

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Geometry of contour fillings on a matching cylinder

The carrier here is the infinite cylinder `ℤ³ / Γ_M`, where `Γ_M` is the period lattice of a
matching. A contour is a finite, nonempty, edge-connected plaquette cochain which is the
disagreement boundary of a finite-support filling. This is the zero-end convention in
the proof of Proposition 6.25 [`prop:ising-contour-kernel`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- Cubes on the infinite cylinder with matching period lattice `Γ_M`. -/
abbrev MatchingCylinderCube {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) :=
  Cube ⧸ matchingPeriodLattice P

/-- A quotient plaquette is indexed by its lower cube and its bond orientation. -/
abbrev MatchingCylinderPlaquette {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) :=
  MatchingCylinderCube P × Fin 3

/-- The quotient class of a lifted plaquette. -/
def matchingCylinderPlaquetteMk {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (b : Bond) : MatchingCylinderPlaquette P :=
  (QuotientAddGroup.mk b.1, b.2)

/-- The boundary cochain of a filling on the matching cylinder. -/
def matchingCylinderBoundary {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (F : MatchingCylinderCube P → Bool) :
    Set (MatchingCylinderPlaquette P) :=
  {p | F p.1 ≠ F (p.1 + QuotientAddGroup.mk (TiltedIsing.unitVec p.2))}

/-- Two quotient plaquettes are adjacent when suitable lifts share a dual edge. -/
def matchingCylinderPlaquetteAdj {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) (p q : MatchingCylinderPlaquette P) : Prop :=
  ∃ b b' : Bond, matchingCylinderPlaquetteMk P b = p ∧
    matchingCylinderPlaquetteMk P b' = q ∧ TiltedIsing.PlaquetteAdj b b'

/-- The graph of quotient plaquettes on the matching cylinder. -/
def matchingCylinderPlaquetteGraph {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) : SimpleGraph (MatchingCylinderPlaquette P) :=
  SimpleGraph.fromRel (matchingCylinderPlaquetteAdj P)

/-- A matching-cylinder contour is a finite nonempty connected closed plaquette cochain. The
cochain is closed because it is the boundary of `filling`; its finite support is the
zero-at-both-ends condition. -/
structure MatchingCylinderContour {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) where
  filling : MatchingCylinderCube P → Bool
  filling_finite : {q | filling q = true}.Finite
  boundary_nonempty : (matchingCylinderBoundary P filling).Nonempty
  boundary_finite : (matchingCylinderBoundary P filling).Finite
  boundary_connected :
    ((matchingCylinderPlaquetteGraph P).induce
      (matchingCylinderBoundary P filling)).Connected

/-- The plaquette count of a matching-cylinder contour. -/
noncomputable def matchingCylinderContourSize {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ : MatchingCylinderContour P) : ℕ :=
  (matchingCylinderBoundary P γ.filling).ncard

/-- The zero-end filling of a contour. -/
def matchingCylinderContourFilling {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ : MatchingCylinderContour P) :
    MatchingCylinderCube P → Bool := γ.filling

/-- The descended diagonal height on the matching cylinder, including zero-density sectors. -/
noncomputable def matchingCylinderHeight (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) → ℝ :=
  Classical.choose ((diagonal_height_function_node n Θ₁ Θ₂ M).2.1)

/-- The descended height agrees with `ell` on every lifted cube. -/
theorem matchingCylinderHeight_mk (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x : Cube) :
    matchingCylinderHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk x) =
      diagonalHeightFunction n Θ₁ Θ₂ M x :=
  Classical.choose_spec ((diagonal_height_function_node n Θ₁ Θ₂ M).2.1) x

private theorem diagonalHeightFunction_add_local (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x y : Cube) :
    diagonalHeightFunction n Θ₁ Θ₂ M (x + y) =
      diagonalHeightFunction n Θ₁ Θ₂ M x + diagonalHeightFunction n Θ₁ Θ₂ M y := by
  simp [diagonalHeightFunction, Prod.add_def]
  ring

private theorem diagonalHeightFunction_zsmul_local (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (k : ℤ) (x : Cube) :
    diagonalHeightFunction n Θ₁ Θ₂ M (k • x) =
      (k : ℝ) * diagonalHeightFunction n Θ₁ Θ₂ M x := by
  simp [diagonalHeightFunction, Prod.smul_def]
  push_cast
  ring

private theorem matchingCylinderHeight_add_mk (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (y : Cube) :
    matchingCylinderHeight n Θ₁ Θ₂ M
        (q + QuotientAddGroup.mk y) =
      matchingCylinderHeight n Θ₁ Θ₂ M q + diagonalHeightFunction n Θ₁ Θ₂ M y := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
      rw [← QuotientAddGroup.mk_add]
      rw [matchingCylinderHeight_mk, matchingCylinderHeight_mk]
      exact diagonalHeightFunction_add_local n Θ₁ Θ₂ M x y

private theorem matchingCylinderHeight_zsmul_mk (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (k : ℤ) :
    diagonalHeightFunction n Θ₁ Θ₂ M (k • (1, 1, 1)) = (k : ℝ) := by
  have h := diagonalHeightFunction_zsmul_local n Θ₁ Θ₂ M k (1, 1, 1)
  have hone := (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1
  simpa [hone] using h

/-- A diagonal ray has unbounded height and hence visits each cube class at most once. -/
def matchingCylinderDiagonalRay {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (k : ℕ) :
    MatchingCylinderCube P :=
  q + QuotientAddGroup.mk ((k : ℤ) • (1, 1, 1))

private theorem matchingCylinderDiagonalRay_injective (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    Function.Injective (matchingCylinderDiagonalRay q) := by
  intro k l h
  change q + QuotientAddGroup.mk ((k : ℤ) • (1, 1, 1)) =
    q + QuotientAddGroup.mk ((l : ℤ) • (1, 1, 1)) at h
  have hh := congrArg (matchingCylinderHeight n Θ₁ Θ₂ M) h
  rw [matchingCylinderHeight_add_mk n Θ₁ Θ₂ M q ((k : ℤ) • (1, 1, 1)),
    matchingCylinderHeight_add_mk n Θ₁ Θ₂ M q ((l : ℤ) • (1, 1, 1))] at hh
  rw [matchingCylinderHeight_zsmul_mk n Θ₁ Θ₂ M (k : ℤ),
    matchingCylinderHeight_zsmul_mk n Θ₁ Θ₂ M (l : ℤ)] at hh
  exact_mod_cast (add_left_cancel hh)

/-- Every finite-support filling is false somewhere on each infinite diagonal ray. -/
theorem matchingCylinder_finite_support_ray_false
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) → Bool)
    (hF : {q | F q = true}.Finite)
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    ∃ k : ℕ, F (matchingCylinderDiagonalRay q k) = false := by
  classical
  by_contra h
  have hall : ∀ k : ℕ, matchingCylinderDiagonalRay q k ∈ {x | F x = true} := by
    intro k
    simp only [Set.mem_setOf_eq]
    cases hv : F (matchingCylinderDiagonalRay q k) with
    | false => exact (h ⟨k, hv⟩).elim
    | true => rfl
  have hinf := Set.infinite_of_injective_forall_mem
    (matchingCylinderDiagonalRay_injective n Θ₁ Θ₂ M q) hall
  obtain ⟨x, hx, hxnot⟩ := hinf.exists_notMem_finite hF
  exact hxnot hx

/-- The ray toward the lower diagonal end. -/
def matchingCylinderNegativeDiagonalRay {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (k : ℕ) :
    MatchingCylinderCube P :=
  q + QuotientAddGroup.mk ((-(k : ℤ)) • (1, 1, 1))

private theorem matchingCylinderNegativeDiagonalRay_height (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (k : ℕ) :
    matchingCylinderHeight n Θ₁ Θ₂ M (matchingCylinderNegativeDiagonalRay q k) =
      matchingCylinderHeight n Θ₁ Θ₂ M q - (k : ℝ) := by
  change matchingCylinderHeight n Θ₁ Θ₂ M
      (q + QuotientAddGroup.mk ((-(k : ℤ)) • (1, 1, 1))) = _
  rw [matchingCylinderHeight_add_mk, matchingCylinderHeight_zsmul_mk]
  simp only [Int.cast_neg, Int.cast_natCast]
  ring

private theorem matchingCylinderNegativeDiagonalRay_injective (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    Function.Injective (matchingCylinderNegativeDiagonalRay q) := by
  intro k l h
  have hh := congrArg (matchingCylinderHeight n Θ₁ Θ₂ M) h
  rw [matchingCylinderNegativeDiagonalRay_height, matchingCylinderNegativeDiagonalRay_height] at hh
  have hcast : (k : ℝ) = (l : ℝ) := by linarith
  exact_mod_cast hcast

private theorem matchingCylinder_finite_support_negative_ray_false
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) → Bool)
    (hF : {q | F q = true}.Finite)
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    ∃ k : ℕ, F (matchingCylinderNegativeDiagonalRay q k) = false := by
  classical
  by_contra h
  have hall : ∀ k : ℕ,
      matchingCylinderNegativeDiagonalRay q k ∈ {x | F x = true} := by
    intro k
    simp only [Set.mem_setOf_eq]
    cases hv : F (matchingCylinderNegativeDiagonalRay q k) with
    | false => exact (h ⟨k, hv⟩).elim
    | true => rfl
  have hinf := Set.infinite_of_injective_forall_mem
    (matchingCylinderNegativeDiagonalRay_injective n Θ₁ Θ₂ M q) hall
  obtain ⟨x, hx, hxnot⟩ := hinf.exists_notMem_finite hF
  exact hxnot hx

theorem matchingCylinderBool_sequence_change {F : ℕ → Bool} {N : ℕ}
    (h0 : F 0 = true) (hN : F N = false) :
    ∃ k < N, F k ≠ F (k + 1) := by
  have hnot : ¬ (∀ k < N, F k = F (k + 1)) := by
    intro hall
    have hchain : ∀ n ≤ N, F 0 = F n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro hn
          calc
            F 0 = F n := ih (by omega)
            _ = F (n + 1) := hall n (by omega)
    have hend := hchain N le_rfl
    rw [h0, hN] at hend
    cases hend
  push_neg at hnot
  exact hnot

/-- The quotient ℓ∞ metric, in integer coordinates: the quotient difference has a
representative whose covering ℓ∞ norm is at most `r`. This is equivalent to minimizing
`‖x - y - γ‖∞` over the matching period lattice `Γ_M`. -/
def matchingCylinderDistanceWithin {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (x y : MatchingCylinderCube P) (r : ℕ) : Prop :=
  ∃ d : Cube, QuotientAddGroup.mk d = x - y ∧
    |d.1| ≤ r ∧ |d.2.1| ≤ r ∧ |d.2.2| ≤ r

/-- The quotient ℓ∞ distance is at most the real radius `R`, expressed by a minimizing
covering-lattice representative. -/
def matchingCylinderDistanceBound {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (x y : MatchingCylinderCube P) (R : ℝ) : Prop :=
  ∃ d : Cube, QuotientAddGroup.mk d = x - y ∧
    |(d.1 : ℝ)| ≤ R ∧ |(d.2.1 : ℝ)| ≤ R ∧ |(d.2.2 : ℝ)| ≤ R

theorem matchingCylinderDistanceWithin_to_bound {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} {x y : MatchingCylinderCube P} {r : ℕ}
    (h : matchingCylinderDistanceWithin x y r) :
    matchingCylinderDistanceBound x y (r : ℝ) := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  refine ⟨d, hd, ?_, ?_, ?_⟩
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃

private theorem matchingCylinderDiagonalStep_crossing
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    (F : MatchingCylinderCube P → Bool) (q : MatchingCylinderCube P)
    (hchange : F q ≠ F (q + QuotientAddGroup.mk (1, 1, 1))) :
    (q, 0) ∈ matchingCylinderBoundary P F ∨
      (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0), 1) ∈
        matchingCylinderBoundary P F ∨
      (q + QuotientAddGroup.mk
        (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1), 2) ∈
        matchingCylinderBoundary P F := by
  let q₁ := q + QuotientAddGroup.mk (TiltedIsing.unitVec 0)
  let q₂ := q₁ + QuotientAddGroup.mk (TiltedIsing.unitVec 1)
  let q₃ := q₂ + QuotientAddGroup.mk (TiltedIsing.unitVec 2)
  have hvec : TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1 + TiltedIsing.unitVec 2 =
      (1, 1, 1) := by norm_num [TiltedIsing.unitVec]
  have hclass : (QuotientAddGroup.mk
      (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1 + TiltedIsing.unitVec 2) =
        (QuotientAddGroup.mk (TiltedIsing.unitVec 0) : MatchingCylinderCube P) +
          QuotientAddGroup.mk (TiltedIsing.unitVec 1) +
            QuotientAddGroup.mk (TiltedIsing.unitVec 2)) := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
  have hlast : q₃ = q + QuotientAddGroup.mk (1, 1, 1) := by
    dsimp [q₃, q₂, q₁]
    calc
      q + QuotientAddGroup.mk (TiltedIsing.unitVec 0) +
          QuotientAddGroup.mk (TiltedIsing.unitVec 1) +
          QuotientAddGroup.mk (TiltedIsing.unitVec 2) =
        q + (QuotientAddGroup.mk (TiltedIsing.unitVec 0) +
          QuotientAddGroup.mk (TiltedIsing.unitVec 1) +
            QuotientAddGroup.mk (TiltedIsing.unitVec 2)) := by abel
      _ = q + QuotientAddGroup.mk
          (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1 + TiltedIsing.unitVec 2) := by
            rw [← hclass]
      _ = q + QuotientAddGroup.mk (1, 1, 1) := by rw [hvec]
  by_cases h0 : F q ≠ F q₁
  · left
    change F q ≠ F (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0))
    exact h0
  · have heq0 : F q = F q₁ := by
      by_contra hne
      exact h0 hne
    by_cases h1 : F q₁ ≠ F q₂
    · right
      left
      change F q₁ ≠ F (q₁ + QuotientAddGroup.mk (TiltedIsing.unitVec 1))
      exact h1
    · have heq1 : F q₁ = F q₂ := by
        by_contra hne
        exact h1 hne
      by_cases h2 : F q₂ ≠ F q₃
      · right
        right
        have hq₂ : q₂ = q + QuotientAddGroup.mk
            (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) := by
          dsimp [q₂, q₁]
          calc
            q + QuotientAddGroup.mk (TiltedIsing.unitVec 0) +
                QuotientAddGroup.mk (TiltedIsing.unitVec 1) =
              q + (QuotientAddGroup.mk (TiltedIsing.unitVec 0) +
                QuotientAddGroup.mk (TiltedIsing.unitVec 1)) := by abel
            _ = q + QuotientAddGroup.mk
                (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) := by
                  rw [← QuotientAddGroup.mk_add]
        rw [← hq₂]
        change F q₂ ≠ F (q₂ + QuotientAddGroup.mk (TiltedIsing.unitVec 2))
        exact h2
      · have heq2 : F q₂ = F q₃ := by
          by_contra hne
          exact h2 hne
        have hfinish : F q = F (q + QuotientAddGroup.mk (1, 1, 1)) := by
          calc
            F q = F q₁ := heq0
            _ = F q₂ := heq1
            _ = F q₃ := heq2
            _ = F (q + QuotientAddGroup.mk (1, 1, 1)) := by rw [hlast]
        exact (hchange hfinish).elim

private theorem matchingCylinderDiagonalRay_height (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) (k : ℕ) :
    matchingCylinderHeight n Θ₁ Θ₂ M (matchingCylinderDiagonalRay q k) =
      matchingCylinderHeight n Θ₁ Θ₂ M q + (k : ℝ) := by
  change matchingCylinderHeight n Θ₁ Θ₂ M
      (q + QuotientAddGroup.mk ((k : ℤ) • (1, 1, 1))) = _
  rw [matchingCylinderHeight_add_mk, matchingCylinderHeight_zsmul_mk]
  norm_cast

private theorem diagonalFaceDensity_nonneg_local (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    0 ≤ diagonalFaceDensity n Θ₁ Θ₂ M i := by
  unfold diagonalFaceDensity
  positivity

private theorem diagonalHeightFunction_unitVec (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (i : Fin 3) :
    diagonalHeightFunction n Θ₁ Θ₂ M (TiltedIsing.unitVec i) =
      diagonalFaceDensity n Θ₁ Θ₂ M i := by
  fin_cases i <;> simp [diagonalHeightFunction, TiltedIsing.unitVec]

private theorem diagonalHeightFunction_unitVec01 (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    diagonalHeightFunction n Θ₁ Θ₂ M
      (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) =
        diagonalFaceDensity n Θ₁ Θ₂ M 0 + diagonalFaceDensity n Θ₁ Θ₂ M 1 := by
  rw [diagonalHeightFunction_add_local, diagonalHeightFunction_unitVec,
    diagonalHeightFunction_unitVec]

private theorem diagonalFaceDensity_sum_one_local (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    diagonalFaceDensity n Θ₁ Θ₂ M 0 + diagonalFaceDensity n Θ₁ Θ₂ M 1 +
      diagonalFaceDensity n Θ₁ Θ₂ M 2 = 1 := by
  have hone := (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1
  simpa [diagonalHeightFunction, TiltedIsing.unitVec] using hone

private theorem matchingCylinderDistanceWithin_add_mk {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (v : Cube) (r : ℕ)
    (h₁ : |v.1| ≤ r) (h₂ : |v.2.1| ≤ r) (h₃ : |v.2.2| ≤ r) :
    matchingCylinderDistanceWithin q (q + QuotientAddGroup.mk v) r := by
  refine ⟨-v, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (-v) = -(QuotientAddGroup.mk v) := by rw [QuotientAddGroup.mk_neg]
      _ = q - (q + QuotientAddGroup.mk v) := by abel
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

private theorem matchingCylinderDiagonalRay_succ {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (k : ℕ) :
    matchingCylinderDiagonalRay q (k + 1) =
      matchingCylinderDiagonalRay q k + QuotientAddGroup.mk (1, 1, 1) := by
  change q + QuotientAddGroup.mk (((k + 1 : ℕ) : ℤ) • (1, 1, 1)) =
    (q + QuotientAddGroup.mk ((k : ℤ) • (1, 1, 1))) +
      QuotientAddGroup.mk (1, 1, 1)
  have hscalar : (((k + 1 : ℕ) : ℤ) • ((1, 1, 1) : Cube)) =
      (k : ℤ) • ((1, 1, 1) : Cube) + ((1, 1, 1) : Cube) := by
    ext <;> simp [Prod.smul_def, Nat.cast_succ, add_zsmul, one_zsmul]
  rw [hscalar, QuotientAddGroup.mk_add]
  abel

private theorem matchingCylinderNegativeDiagonalRay_succ {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (k : ℕ) :
    matchingCylinderNegativeDiagonalRay q k =
      matchingCylinderNegativeDiagonalRay q (k + 1) + QuotientAddGroup.mk (1, 1, 1) := by
  change q + QuotientAddGroup.mk ((-(k : ℤ)) • (1, 1, 1)) =
    (q + QuotientAddGroup.mk ((-((k + 1 : ℕ) : ℤ)) • (1, 1, 1))) +
      QuotientAddGroup.mk (1, 1, 1)
  have hscalar : (-((k + 1 : ℕ) : ℤ)) • ((1, 1, 1) : Cube) +
      ((1, 1, 1) : Cube) = (-(k : ℤ)) • ((1, 1, 1) : Cube) := by
    ext <;> simp [Prod.smul_def, Nat.cast_succ, add_zsmul, one_zsmul] <;> ring
  calc
    q + QuotientAddGroup.mk ((-(k : ℤ)) • (1, 1, 1)) =
        q + QuotientAddGroup.mk
          ((-((k + 1 : ℕ) : ℤ)) • (1, 1, 1) + (1, 1, 1)) := by rw [hscalar]
    _ = q + QuotientAddGroup.mk ((-((k + 1 : ℕ) : ℤ)) • (1, 1, 1)) +
          QuotientAddGroup.mk (1, 1, 1) := by
            rw [QuotientAddGroup.mk_add]
            abel
    _ = (q + QuotientAddGroup.mk ((-((k + 1 : ℕ) : ℤ)) • (1, 1, 1))) +
          QuotientAddGroup.mk (1, 1, 1) := by abel

private theorem matchingCylinderDiagonalRay_distance {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (k : ℕ) :
    matchingCylinderDistanceWithin q (matchingCylinderDiagonalRay q k) k := by
  change matchingCylinderDistanceWithin q
    (q + QuotientAddGroup.mk ((k : ℤ) • (1, 1, 1))) k
  apply matchingCylinderDistanceWithin_add_mk
  all_goals simp [Prod.smul_def]

/-- On one diagonal step, the contour contains a face within one lattice unit of the lower end;
the face height lies between the heights of the two diagonal endpoints. -/
private theorem matchingCylinderDiagonalStep_faceBounds
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (F : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) → Bool)
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (hchange : F q ≠ F (q + QuotientAddGroup.mk (1, 1, 1))) :
    ∃ p ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) F,
      matchingCylinderDistanceWithin q p.1 1 ∧
      matchingCylinderHeight n Θ₁ Θ₂ M q ≤
        matchingCylinderHeight n Θ₁ Θ₂ M p.1 ∧
      matchingCylinderHeight n Θ₁ Θ₂ M p.1 ≤
        matchingCylinderHeight n Θ₁ Θ₂ M
          (q + QuotientAddGroup.mk (1, 1, 1)) := by
  have htop : matchingCylinderHeight n Θ₁ Θ₂ M
      (q + QuotientAddGroup.mk (1, 1, 1)) =
        matchingCylinderHeight n Θ₁ Θ₂ M q + 1 := by
    rw [matchingCylinderHeight_add_mk]
    rw [(diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1]
  rcases matchingCylinderDiagonalStep_crossing F q hchange with hp0 | hp1 | hp2
  · refine ⟨(q, 0), hp0, ?_, ?_⟩
    · simpa using matchingCylinderDistanceWithin_add_mk q (0 : Cube) 1 (by simp)
        (by simp) (by simp)
    · constructor
      · exact le_rfl
      · rw [htop]
        linarith
  · have hρ0 := diagonalFaceDensity_nonneg_local n Θ₁ Θ₂ M 0
    have hρ1 := diagonalFaceDensity_nonneg_local n Θ₁ Θ₂ M 1
    have hρ2 := diagonalFaceDensity_nonneg_local n Θ₁ Θ₂ M 2
    have hsum := diagonalFaceDensity_sum_one_local n Θ₁ Θ₂ M
    have hρ0le : diagonalFaceDensity n Θ₁ Θ₂ M 0 ≤ 1 := by linarith
    have hface : matchingCylinderHeight n Θ₁ Θ₂ M
        (q + QuotientAddGroup.mk (TiltedIsing.unitVec 0)) =
          matchingCylinderHeight n Θ₁ Θ₂ M q + diagonalFaceDensity n Θ₁ Θ₂ M 0 := by
      rw [matchingCylinderHeight_add_mk, diagonalHeightFunction_unitVec]
    refine ⟨(q + QuotientAddGroup.mk (TiltedIsing.unitVec 0), 1), hp1, ?_, ?_⟩
    · apply matchingCylinderDistanceWithin_add_mk
      · simp [TiltedIsing.unitVec]
      · simp [TiltedIsing.unitVec]
      · simp [TiltedIsing.unitVec]
    · rw [hface, htop]
      constructor <;> linarith

  · have hρ0 := diagonalFaceDensity_nonneg_local n Θ₁ Θ₂ M 0
    have hρ1 := diagonalFaceDensity_nonneg_local n Θ₁ Θ₂ M 1
    have hρ2 := diagonalFaceDensity_nonneg_local n Θ₁ Θ₂ M 2
    have hsum := diagonalFaceDensity_sum_one_local n Θ₁ Θ₂ M
    have hρ01nonneg : 0 ≤ diagonalFaceDensity n Θ₁ Θ₂ M 0 +
        diagonalFaceDensity n Θ₁ Θ₂ M 1 := add_nonneg hρ0 hρ1
    have hρ01le : diagonalFaceDensity n Θ₁ Θ₂ M 0 +
        diagonalFaceDensity n Θ₁ Θ₂ M 1 ≤ 1 := by linarith
    have hface : matchingCylinderHeight n Θ₁ Θ₂ M
        (q + QuotientAddGroup.mk
          (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1)) =
          matchingCylinderHeight n Θ₁ Θ₂ M q +
            diagonalFaceDensity n Θ₁ Θ₂ M 0 + diagonalFaceDensity n Θ₁ Θ₂ M 1 := by
      rw [matchingCylinderHeight_add_mk, diagonalHeightFunction_unitVec01]
      ring
    refine ⟨(q + QuotientAddGroup.mk
        (TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1), 2), hp2, ?_, ?_⟩
    · apply matchingCylinderDistanceWithin_add_mk
      · simp [TiltedIsing.unitVec]
      · simp [TiltedIsing.unitVec]
      · simp [TiltedIsing.unitVec]
    · rw [hface, htop]
      constructor <;> linarith

/-- Plaquette height uses the lower-cube coordinate, the convention for `ell(x)` in the source.
The metric estimates use the plaquette-centre coordinates defined below. -/
noncomputable def matchingCylinderPlaquetteHeight
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (p : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) : ℝ :=
  matchingCylinderHeight n Θ₁ Θ₂ M p.1

/-- Coordinate ℓ¹ distance between lower-cube coordinates. -/
def cubeL1Distance (x y : Cube) : ℤ :=
  |x.1 - y.1| + |x.2.1 - y.2.1| + |x.2.2 - y.2.2|

/-- Absolute height change is bounded by two times the length of a quotient plaquette path. -/
theorem height_walk_difference_bound {V : Type*}
    {G : SimpleGraph V} (h : V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v),
      (∀ {x y : V}, G.Adj x y → |h x - h y| ≤ 2) →
        |h u - h v| ≤ 2 * w.length := by
  intro u v w
  induction w with
  | nil =>
      intro _
      simp
  | @cons u v z hadj w ih =>
      intro hstep
      have htri : |h u - h z| ≤ |h u - h v| + |h v - h z| := by
        have heq : h u - h z = (h u - h v) + (h v - h z) := by ring
        rw [heq]
        exact abs_add_le _ _
      calc
        |h u - h z| ≤ |h u - h v| + |h v - h z| := htri
        _ ≤ 2 + 2 * w.length := add_le_add (hstep hadj) (ih hstep)
        _ = 2 * (w.length + 1) := by ring
        _ = 2 * (SimpleGraph.Walk.cons hadj w).length := by
          rw [SimpleGraph.Walk.length_cons]
          push_cast
          ring

/-- A pair of plaquettes sharing a dual edge has lower-cube coordinates at ℓ¹ distance at
most two. -/
theorem plaquetteAdj_base_l1_le_two {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : cubeL1Distance b.1 b'.1 ≤ 2 := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  fin_cases i <;> fin_cases j <;>
    rcases hb with hb | hb | hb | hb <;>
    rcases hb' with hb' | hb' | hb' | hb' <;>
    subst_vars <;> simp [cubeL1Distance, TiltedIsing.unitVec] at * <;> omega

private theorem plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem matchingCylinderPlaquetteAdj_symm {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) : matchingCylinderPlaquetteAdj P q p := by
  rcases h with ⟨b, b', hb, hb', hplaquette⟩
  exact ⟨b', b, hb', hb, plaquetteAdj_symm hplaquette⟩

private theorem matchingCylinderPlaquetteHeight_step_bound
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {p q : MatchingCylinderPlaquette
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))}
    (h : matchingCylinderPlaquetteAdj
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) p q) :
    |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
      matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q| ≤ 2 := by
  rcases h with ⟨b, b', hb, hb', hplaquette⟩
  have hbase := plaquetteAdj_base_l1_le_two hplaquette
  have hlip := (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.2
  have hval : matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p =
      diagonalHeightFunction n Θ₁ Θ₂ M b.1 := by
    change matchingCylinderHeight n Θ₁ Θ₂ M p.1 = _
    rw [← hb]
    exact matchingCylinderHeight_mk n Θ₁ Θ₂ M b.1
  have hval' : matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q =
      diagonalHeightFunction n Θ₁ Θ₂ M b'.1 := by
    change matchingCylinderHeight n Θ₁ Θ₂ M q.1 = _
    rw [← hb']
    exact matchingCylinderHeight_mk n Θ₁ Θ₂ M b'.1
  rw [hval, hval']
  have hcoord := hlip b.1 b'.1
  have hbase' := hbase
  unfold cubeL1Distance at hbase'
  have hbaseR : (cubeL1Distance b.1 b'.1 : ℝ) ≤ 2 := by
    change ((|b.1.1 - b'.1.1| + |b.1.2.1 - b'.1.2.1| +
      |b.1.2.2 - b'.1.2.2| : ℤ) : ℝ) ≤ 2
    exact_mod_cast hbase'
  have hcoordR : |diagonalHeightFunction n Θ₁ Θ₂ M b.1 -
      diagonalHeightFunction n Θ₁ Θ₂ M b'.1| ≤
        (cubeL1Distance b.1 b'.1 : ℝ) := by
    simpa [cubeL1Distance] using hcoord
  exact hcoordR.trans hbaseR

/-- The diagonal-height range of a connected matching-cylinder contour is bounded by its
plaquette count. -/
theorem matchingCylinderContour_heightRange
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    ∀ p ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
    ∀ q ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
      |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
        matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q| ≤
          2 * (matchingCylinderContourSize γ : ℝ) := by
  classical
  intro p hp q hq
  let S := matchingCylinderBoundary
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling
  let G := matchingCylinderPlaquetteGraph
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
  let H := G.induce S
  letI : Finite (↥S) := Set.finite_coe_iff.mpr (by simpa [S] using γ.boundary_finite)
  letI : Fintype (↥S) := Fintype.ofFinite (↥S)
  have hconn : H.Connected := by
    simpa [H, G, S] using γ.boundary_connected
  obtain ⟨w, hw⟩ := hconn.exists_isPath ⟨p, hp⟩ ⟨q, hq⟩
  have hstep : ∀ {x y : {x // x ∈ S}}, H.Adj x y →
      |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M x.1 -
        matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M y.1| ≤ 2 := by
    intro x y hadj
    rcases hadj with ⟨hne, hrel⟩
    rcases hrel with hxy | hyx
    · exact matchingCylinderPlaquetteHeight_step_bound n Θ₁ Θ₂ M hxy
    · have hsymm := matchingCylinderPlaquetteAdj_symm hyx
      simpa [abs_sub_comm] using
        matchingCylinderPlaquetteHeight_step_bound n Θ₁ Θ₂ M hsymm
  let hSub : {x // x ∈ S} → ℝ :=
    fun x => matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M x.1
  have hwalk := @height_walk_difference_bound {x // x ∈ S} H hSub
    ⟨p, hp⟩ ⟨q, hq⟩ w hstep
  have hwalk' : |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
      matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q| ≤ 2 * w.length := by
    simpa [hSub] using hwalk
  have hlen : w.length < Fintype.card {x // x ∈ S} := hw.length_lt
  have hcard : Fintype.card {x // x ∈ S} = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hlen' : w.length ≤ matchingCylinderContourSize γ := by
    calc
      w.length ≤ Fintype.card {x // x ∈ S} := Nat.le_of_lt hlen
      _ = S.ncard := hcard
      _ = matchingCylinderContourSize γ := by
        simp [matchingCylinderContourSize, S]
  calc
    |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
        matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q|
      ≤ 2 * w.length := hwalk'
    _ ≤ 2 * matchingCylinderContourSize γ := by
      exact_mod_cast Nat.mul_le_mul_left 2 hlen'

/-- The infinite diagonal direction is not a period of a matching cylinder. -/
theorem diagonalStep_not_mem_matchingPeriodLattice {L : AddSubgroup HexCoord}
    (P : PeriodicHoneycombMatching L) {k : ℤ} (hk : k ≠ 0) :
    k • (1, 1, 1) ∉ matchingPeriodLattice P := by
  let d : Cube := (1, 1, 1)
  intro h
  rcases h with ⟨t, ht⟩
  have hp := matchingPeriodHom_projection P t
  have hdiag : TiltedIsing.Impl.Lozenge.diagonalProjection (k • (1, 1, 1)) =
      t.val := by
    rw [← ht]
    exact hp
  have hzero : TiltedIsing.Impl.Lozenge.diagonalProjection (k • d) = (0, 0) := by
    change TiltedIsing.Impl.Tetris.diagProj (k • d) = (0, 0)
    simp [TiltedIsing.Impl.Tetris.diagProj, Prod.smul_def, d]
  have ht0 : t.val = 0 := hdiag.symm.trans hzero
  have hperiod0 : matchingPeriodHom P t = 0 := by
    have : t = 0 := Subtype.ext ht0
    subst t
    simp
  have hkvec : k • d = 0 := by
    calc
      k • d = matchingPeriodHom P t := ht.symm
      _ = 0 := hperiod0
  have hkzero : k = 0 := by
    have hcoord := congrArg (fun x : Cube => x.1) hkvec
    simpa [Prod.smul_def, d] using hcoord
  exact hk hkzero

/-- The matching-period quotient of two lifted cube or plaquette centres is measured by the
quotient of the covering ℓ∞ metric; doubled integer coordinates avoid half-integral centres. -/
def matchingCubeCoord (x : Cube) (i : Fin 3) : ℤ :=
  Fin.cases x.1 (Fin.cases x.2.1 (fun _ => x.2.2)) i

theorem matchingCylinderDistanceWithin_mono {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} {x y : MatchingCylinderCube P} {r s : ℕ}
    (h : matchingCylinderDistanceWithin x y r) (hrs : r ≤ s) :
    matchingCylinderDistanceWithin x y s := by
  rcases h with ⟨d, hd, hn⟩
  exact ⟨d, hd, hn.1.trans (by exact_mod_cast hrs),
    hn.2.1.trans (by exact_mod_cast hrs), hn.2.2.trans (by exact_mod_cast hrs)⟩

private theorem matchingCylinderDistanceWithin_triangle {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} {x y z : MatchingCylinderCube P} {r s : ℕ}
    (hxy : matchingCylinderDistanceWithin x y r)
    (hyz : matchingCylinderDistanceWithin y z s) :
    matchingCylinderDistanceWithin x z (r + s) := by
  rcases hxy with ⟨d, hd, hcoord⟩
  rcases hyz with ⟨e, he, hcoord'⟩
  refine ⟨d + e, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (d + e) = QuotientAddGroup.mk d + QuotientAddGroup.mk e :=
        by rw [QuotientAddGroup.mk_add]
      _ = (x - y) + (y - z) := by rw [hd, he]
      _ = x - z := by abel
  · change |d.1 + e.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.1 + e.1| ≤ |d.1| + |e.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.1 hcoord'.1
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.1 + e.2.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.1 + e.2.1| ≤ |d.2.1| + |e.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.2.1 hcoord'.2.1
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.2 + e.2.2| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.2 + e.2.2| ≤ |d.2.2| + |e.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.2.2 hcoord'.2.2
      _ = ((r + s : ℕ) : ℤ) := by simp

/-- A filled cube lies within a linear quotient distance of the contour. The proof chooses an
upper diagonal ray, uses the zero value at its far end, and bounds its first crossing by the
height range of the connected contour. -/
theorem matchingCylinderContour_filledCube_near
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (hq : γ.filling q = true) :
    ∃ p ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
      matchingCylinderDistanceWithin q p.1 (5 * matchingCylinderContourSize γ) := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let S := matchingCylinderBoundary P γ.filling
  obtain ⟨p₀, hp₀⟩ := γ.boundary_nonempty
  let m := matchingCylinderContourSize γ
  have hmpos : 0 < m := by
    dsimp [m, matchingCylinderContourSize]
    letI : Finite (↥S) := Set.finite_coe_iff.mpr (by simpa [S] using γ.boundary_finite)
    letI : Fintype (↥S) := Fintype.ofFinite (↥S)
    have hne : Nonempty (↥S) := ⟨⟨p₀, hp₀⟩⟩
    have hcard : 0 < Fintype.card (↥S) := Fintype.card_pos_iff.mpr hne
    have hcard' : Fintype.card (↥S) = S.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [← hcard']
    exact hcard
  have hmle : 1 ≤ m := Nat.succ_le_iff.mpr hmpos
  have hrange (p : MatchingCylinderPlaquette P) (hp : p ∈ S) :
      |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
        matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p₀| ≤ 2 * (m : ℝ) := by
    simpa [P, S, m, matchingCylinderPlaquetteHeight] using
      matchingCylinderContour_heightRange n Θ₁ Θ₂ M γ p hp p₀ hp₀
  have hqLower :
      matchingCylinderHeight n Θ₁ Θ₂ M q ≥
        matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p₀ - 2 * (m : ℝ) := by
    by_contra h
    have hlow : matchingCylinderHeight n Θ₁ Θ₂ M q <
        matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p₀ - 2 * (m : ℝ) := by linarith
    obtain ⟨k, hk⟩ := matchingCylinder_finite_support_negative_ray_false
      n Θ₁ Θ₂ M γ.filling γ.filling_finite q
    have h0 : γ.filling (matchingCylinderNegativeDiagonalRay q 0) = true := by
      simpa [matchingCylinderNegativeDiagonalRay] using hq
    obtain ⟨i, hi, hchange⟩ := matchingCylinderBool_sequence_change
      (F := fun j => γ.filling (matchingCylinderNegativeDiagonalRay q j)) h0 hk
    have hstep : γ.filling (matchingCylinderNegativeDiagonalRay q (i + 1)) ≠
        γ.filling (matchingCylinderNegativeDiagonalRay q (i + 1) +
          QuotientAddGroup.mk (1, 1, 1)) := by
      rw [← matchingCylinderNegativeDiagonalRay_succ q i]
      exact hchange.symm
    obtain ⟨p, hp, _, hpLower, hpUpper⟩ :=
      matchingCylinderDiagonalStep_faceBounds n Θ₁ Θ₂ M γ.filling
        (matchingCylinderNegativeDiagonalRay q (i + 1)) hstep
    have hray := matchingCylinderNegativeDiagonalRay_height n Θ₁ Θ₂ M q (i + 1)
    have hboundary := (abs_le.mp (hrange p hp)).1
    change -(2 * (m : ℝ)) ≤ matchingCylinderHeight n Θ₁ Θ₂ M p.1 -
      matchingCylinderHeight n Θ₁ Θ₂ M p₀.1 at hboundary
    have hlow' : matchingCylinderHeight n Θ₁ Θ₂ M q <
        matchingCylinderHeight n Θ₁ Θ₂ M p₀.1 - 2 * (m : ℝ) := by
      simpa [matchingCylinderPlaquetteHeight] using hlow
    have hhigh : matchingCylinderNegativeDiagonalRay q (i + 1) +
        QuotientAddGroup.mk (1, 1, 1) = matchingCylinderNegativeDiagonalRay q i := by
      symm
      exact matchingCylinderNegativeDiagonalRay_succ q i
    have hrayHigh := matchingCylinderNegativeDiagonalRay_height n Θ₁ Θ₂ M q i
    rw [hhigh, hrayHigh] at hpUpper
    have hi0 : 0 ≤ ((i : ℝ)) := by positivity
    linarith
  obtain ⟨k, hk⟩ := matchingCylinder_finite_support_ray_false
    n Θ₁ Θ₂ M γ.filling γ.filling_finite q
  have h0 : γ.filling (matchingCylinderDiagonalRay q 0) = true := by
    simpa [matchingCylinderDiagonalRay] using hq
  obtain ⟨i, hi, hchange⟩ := matchingCylinderBool_sequence_change
    (F := fun j => γ.filling (matchingCylinderDiagonalRay q j)) h0 hk
  have hstep : γ.filling (matchingCylinderDiagonalRay q i) ≠
      γ.filling (matchingCylinderDiagonalRay q i + QuotientAddGroup.mk (1, 1, 1)) := by
    rw [← matchingCylinderDiagonalRay_succ q i]
    exact hchange
  obtain ⟨p, hp, hnear, hpLower, hpUpper⟩ :=
    matchingCylinderDiagonalStep_faceBounds n Θ₁ Θ₂ M γ.filling
      (matchingCylinderDiagonalRay q i) hstep
  have hray := matchingCylinderDiagonalRay_height n Θ₁ Θ₂ M q i
  have hboundary := (abs_le.mp (hrange p hp)).2
  change matchingCylinderHeight n Θ₁ Θ₂ M p.1 -
    matchingCylinderHeight n Θ₁ Θ₂ M p₀.1 ≤ 2 * (m : ℝ) at hboundary
  have hqLower' : matchingCylinderHeight n Θ₁ Θ₂ M q ≥
      matchingCylinderHeight n Θ₁ Θ₂ M p₀.1 - 2 * (m : ℝ) := by
    simpa [matchingCylinderPlaquetteHeight] using hqLower
  have hiR : (i : ℝ) ≤ 4 * (m : ℝ) := by
    rw [hray] at hpLower
    linarith [hqLower']
  have hiNat : i ≤ 4 * m := by exact_mod_cast hiR
  have hdist₁ := matchingCylinderDiagonalRay_distance q i
  have hdist₂ := matchingCylinderDistanceWithin_triangle hdist₁ hnear
  have hrad : i + 1 ≤ 5 * m := by omega
  exact ⟨p, hp, matchingCylinderDistanceWithin_mono hdist₂ hrad⟩

private theorem matchingCylinderDistanceWithin_symm {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} {x y : MatchingCylinderCube P} {r : ℕ}
    (h : matchingCylinderDistanceWithin x y r) :
    matchingCylinderDistanceWithin y x r := by
  rcases h with ⟨d, hd, hcoord⟩
  refine ⟨-d, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_neg, hd]
    abel
  · simpa using hcoord.1
  · simpa using hcoord.2.1
  · simpa using hcoord.2.2

/-- The quotient ℓ∞ metric bound on doubled cube or plaquette centres. -/
def matchingCenterWithin {α : Type*} (Γ : AddSubgroup Cube)
    (center : α → Cube) (x y : α) (r : ℕ) : Prop :=
  ∃ γ ∈ Γ, ∀ i : Fin 3,
    Int.natAbs (matchingCubeCoord (center x - center y - (2 • γ)) i) ≤ 2 * r

/-- Doubled centre coordinates for cubes. -/
def matchingCubeCenter2 (x : Cube) : Cube :=
  (2 * x.1 + 1, 2 * x.2.1 + 1, 2 * x.2.2 + 1)

/-- Doubled centre coordinates for plaquettes. -/
def matchingPlaquetteCenter2 (b : Bond) : Cube :=
  (2 * b.1.1 + 1 + (TiltedIsing.unitVec b.2).1,
    2 * b.1.2.1 + 1 + (TiltedIsing.unitVec b.2).2.1,
    2 * b.1.2.2 + 1 + (TiltedIsing.unitVec b.2).2.2)

private theorem matchingCylinderPlaquetteAdj_distance_le_two
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {p q : MatchingCylinderPlaquette P}
    (h : matchingCylinderPlaquetteAdj P p q) :
    matchingCylinderDistanceWithin p.1 q.1 2 := by
  rcases h with ⟨b, b', hb, hb', hadj⟩
  have hb0 : QuotientAddGroup.mk b.1 = p.1 := congrArg Prod.fst hb
  have hb1 : QuotientAddGroup.mk b'.1 = q.1 := congrArg Prod.fst hb'
  have hbase := plaquetteAdj_base_l1_le_two hadj
  refine ⟨b.1 - b'.1, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_sub, hb0, hb1]
  · have hsum : cubeL1Distance b.1 b'.1 ≤ 2 := hbase
    unfold cubeL1Distance at hsum
    have hy : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
    have hz : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
    have h0 : |b.1.1 - b'.1.1| ≤ 2 := by linarith
    simpa using h0
  · have hsum : cubeL1Distance b.1 b'.1 ≤ 2 := hbase
    unfold cubeL1Distance at hsum
    have hx : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
    have hz : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
    have h1 : |b.1.2.1 - b'.1.2.1| ≤ 2 := by linarith
    simpa using h1
  · have hsum : cubeL1Distance b.1 b'.1 ≤ 2 := hbase
    unfold cubeL1Distance at hsum
    have hx : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
    have hy : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
    have h2 : |b.1.2.2 - b'.1.2.2| ≤ 2 := by linarith
    simpa using h2

private theorem matchingCylinderCubeDistance_walk_bound
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {V : Type*} (G : SimpleGraph V) (f : V → MatchingCylinderCube P) :
    ∀ {u v : V} (w : G.Walk u v),
      (∀ {x y : V}, G.Adj x y → matchingCylinderDistanceWithin (f x) (f y) 2) →
        matchingCylinderDistanceWithin (f u) (f v) (2 * w.length) := by
  intro u v w
  induction w with
  | nil =>
      intro _
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · simp
      · simp
  | @cons u v z hadj w ih =>
      intro hstep
      have hfirst := hstep hadj
      have htail := ih hstep
      have hsum := matchingCylinderDistanceWithin_triangle hfirst htail
      have hrad : 2 + 2 * w.length = 2 * (1 + w.length) := by omega
      rw [hrad] at hsum
      simpa [SimpleGraph.Walk.length_cons, Nat.add_comm] using hsum

/-- A connected contour of size `m` has diameter at most `2m` in the matching quotient's
ℓ∞ metric. Plaquettes are located at their lower-cube coordinate. -/
theorem matchingCylinderContour_diameter
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    (γ : MatchingCylinderContour P) :
    ∀ p ∈ matchingCylinderBoundary P γ.filling,
    ∀ q ∈ matchingCylinderBoundary P γ.filling,
      matchingCylinderDistanceWithin p.1 q.1 (2 * matchingCylinderContourSize γ) := by
  classical
  intro p hp q hq
  let S := matchingCylinderBoundary P γ.filling
  let G := matchingCylinderPlaquetteGraph P
  let H := G.induce S
  letI : Finite (↥S) := Set.finite_coe_iff.mpr (by simpa [S] using γ.boundary_finite)
  letI : Fintype (↥S) := Fintype.ofFinite (↥S)
  have hconn : H.Connected := by simpa [H, G, S] using γ.boundary_connected
  obtain ⟨w, hw⟩ := hconn.exists_isPath ⟨p, hp⟩ ⟨q, hq⟩
  have hstep : ∀ {x y : {x // x ∈ S}}, H.Adj x y →
      matchingCylinderDistanceWithin x.1.1 y.1.1 2 := by
    intro x y hadj
    rcases hadj with ⟨hne, hrel⟩
    rcases hrel with hxy | hyx
    · exact matchingCylinderPlaquetteAdj_distance_le_two hxy
    · have hsymm := matchingCylinderPlaquetteAdj_symm hyx
      exact matchingCylinderPlaquetteAdj_distance_le_two hsymm
  have hwalk := @matchingCylinderCubeDistance_walk_bound L P
    {x // x ∈ S} H (fun x => x.1.1) ⟨p, hp⟩ ⟨q, hq⟩ w hstep
  have hlen : w.length < Fintype.card {x // x ∈ S} := hw.length_lt
  have hcard : Fintype.card {x // x ∈ S} = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hlen' : w.length ≤ matchingCylinderContourSize γ := by
    calc
      w.length ≤ Fintype.card {x // x ∈ S} := Nat.le_of_lt hlen
      _ = S.ncard := hcard
      _ = matchingCylinderContourSize γ := by simp [matchingCylinderContourSize, S]
  exact matchingCylinderDistanceWithin_mono hwalk (Nat.mul_le_mul_left 2 hlen')

/-- Cubes in the zero-end filling together with lower-cube anchors of contour plaquettes. -/
def matchingCylinderContourRegion {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (γ : MatchingCylinderContour P) :
    Set (MatchingCylinderCube P) :=
  {q | γ.filling q = true} ∪
    {q | ∃ p ∈ matchingCylinderBoundary P γ.filling, q = p.1}

private theorem matchingCylinderDistanceWithin_self {L : AddSubgroup HexCoord}
    {P : PeriodicHoneycombMatching L} (q : MatchingCylinderCube P) (r : ℕ) :
    matchingCylinderDistanceWithin q q r := by
  refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Every point of the filling-contour region is within `5m` of a contour plaquette anchor. -/
theorem matchingCylinderContourRegion_point_near
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    {q : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))}
    (hq : q ∈ matchingCylinderContourRegion γ) :
    ∃ p ∈ matchingCylinderBoundary
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
      matchingCylinderDistanceWithin q p.1 (5 * matchingCylinderContourSize γ) := by
  rcases hq with hfill | ⟨p, hp, hq⟩
  · exact matchingCylinderContour_filledCube_near n Θ₁ Θ₂ M γ q hfill
  · subst q
    exact ⟨p, hp, matchingCylinderDistanceWithin_self p.1 _⟩

/-- The entire zero-end filling and contour lie in a region of diameter at most `12m` in the
matching cylinder's quotient ℓ∞ metric. The constants do not depend on the sector, including
sectors with a zero face density. -/
theorem matchingCylinderContourRegion_diameter
    (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (γ : MatchingCylinderContour
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))) :
    ∀ x ∈ matchingCylinderContourRegion γ,
    ∀ y ∈ matchingCylinderContourRegion γ,
      matchingCylinderDistanceWithin x y (12 * matchingCylinderContourSize γ) := by
  intro x hx y hy
  obtain ⟨p, hp, hxp⟩ := matchingCylinderContourRegion_point_near n Θ₁ Θ₂ M γ hx
  obtain ⟨q, hq, hyq⟩ := matchingCylinderContourRegion_point_near n Θ₁ Θ₂ M γ hy
  have hpq := matchingCylinderContour_diameter γ p hp q hq
  have hqy := matchingCylinderDistanceWithin_symm hyq
  have hxpq := matchingCylinderDistanceWithin_triangle hxp hpq
  have hxy := matchingCylinderDistanceWithin_triangle hxpq hqy
  have hrad₁ : 5 * matchingCylinderContourSize γ +
      2 * matchingCylinderContourSize γ = 7 * matchingCylinderContourSize γ := by omega
  have hrad₂ : 7 * matchingCylinderContourSize γ +
      5 * matchingCylinderContourSize γ = 12 * matchingCylinderContourSize γ := by omega
  simpa [hrad₁, hrad₂] using hxy

/-- Cylinder part of the filling-geometry estimate, retained as a helper for the complete node
declaration in `IsingContourKernelFillingGeometry.lean`. -/
theorem matchingCylinder_filling_geometry_package :
    ∃ C : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+)
      (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
      (γ : MatchingCylinderContour
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))),
      (∀ p ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
        ∀ q ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
          matchingCylinderDistanceWithin p.1 q.1
            (C * matchingCylinderContourSize γ)) ∧
      (∀ p ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
        ∀ q ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
          |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
            matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q| ≤
              C * (matchingCylinderContourSize γ : ℝ)) ∧
      (∀ q, γ.filling q = true →
        ∃ p ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
          matchingCylinderDistanceWithin q p.1 (C * matchingCylinderContourSize γ)) ∧
      (∀ x ∈ matchingCylinderContourRegion γ,
        ∀ y ∈ matchingCylinderContourRegion γ,
          matchingCylinderDistanceWithin x y (C * matchingCylinderContourSize γ)) := by
  refine ⟨12, ?_⟩
  intro n Θ₁ Θ₂ M γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp q hq
    exact matchingCylinderDistanceWithin_mono
      (matchingCylinderContour_diameter γ p hp q hq) (by omega)
  · intro p hp q hq
    have h := matchingCylinderContour_heightRange n Θ₁ Θ₂ M γ p hp q hq
    calc
      |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
          matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q|
          ≤ 2 * (matchingCylinderContourSize γ : ℝ) := h
      _ ≤ 12 * (matchingCylinderContourSize γ : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · intro q hq
    obtain ⟨p, hp, hdist⟩ := matchingCylinderContour_filledCube_near n Θ₁ Θ₂ M γ q hq
    exact ⟨p, hp, matchingCylinderDistanceWithin_mono hdist (by omega)⟩
  · exact matchingCylinderContourRegion_diameter n Θ₁ Θ₂ M γ

end TiltedIsing.Impl.Ising

end
