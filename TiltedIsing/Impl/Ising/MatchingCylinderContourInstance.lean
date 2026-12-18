-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingContourKernelMatchingPathWeight
public import TiltedIsing.Impl.Ising.IsingContourKernelFillingGeometry

/-! Non-vacuity witness: a nonempty `MatchingCylinderContour` (the boundary of one cube class on the cylinder of
`colMatching 2 2 2`, where no unit vector lies in Γ_M), with its single-cube filling, and applications of
`isingContourKernel_fillingGeometry` and `isingContourKernel_pathWeightBound_matchingCylinder`. -/

@[expose] public section
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising TiltedIsing.Impl.Tetris

namespace CW
open scoped Classical

def colMatching (n Θ₁ Θ₂ : ℕ+) : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) where
  mate v := quotientNeighbor _ v 0
  adjacent v := ⟨0, rfl⟩
  involutive := by
    rintro ⟨p, b⟩
    cases b <;> simp [quotientNeighbor]

variable {L : AddSubgroup HexCoord} (P : PeriodicHoneycombMatching L)

/-- Single-cube filling -/
noncomputable def cubeFilling : MatchingCylinderCube P → Bool :=
  fun q => decide (q = QuotientAddGroup.mk 0)

def Aq (i : Fin 3) : MatchingCylinderPlaquette P := (QuotientAddGroup.mk 0, i)
def Bq (i : Fin 3) : MatchingCylinderPlaquette P := (QuotientAddGroup.mk (-TiltedIsing.unitVec i), i)

theorem boundary_eq (he : ∀ i, TiltedIsing.unitVec i ∉ matchingPeriodLattice P) :
    matchingCylinderBoundary P (cubeFilling P) = {x | ∃ i, x = Aq P i ∨ x = Bq P i} := by
  ext ⟨q, i⟩
  have hne : (QuotientAddGroup.mk (TiltedIsing.unitVec i) : MatchingCylinderCube P) ≠ QuotientAddGroup.mk 0 := by
    intro h
    apply he i
    have := (QuotientAddGroup.eq).1 h
    simpa using this
  simp only [matchingCylinderBoundary, cubeFilling, Set.mem_setOf_eq, Aq, Bq, Prod.mk.injEq]
  constructor
  · intro h
    by_cases hq : q = QuotientAddGroup.mk 0
    · exact ⟨i, Or.inl ⟨hq, rfl⟩⟩
    · have h2 : q + QuotientAddGroup.mk (TiltedIsing.unitVec i) = QuotientAddGroup.mk 0 := by
        by_contra h3
        exact h (by rw [decide_eq_false hq, decide_eq_false h3])
      refine ⟨i, Or.inr ⟨?_, rfl⟩⟩
      rw [show (-TiltedIsing.unitVec i) = -(TiltedIsing.unitVec i) from rfl, QuotientAddGroup.mk_neg]
      exact eq_neg_of_add_eq_zero_left (by simpa using h2)
  · rintro ⟨j, ⟨hq, hj⟩ | ⟨hq, hj⟩⟩
    · subst hj; subst hq
      have h0 : (QuotientAddGroup.mk 0 : MatchingCylinderCube P) + QuotientAddGroup.mk (TiltedIsing.unitVec i) = QuotientAddGroup.mk (TiltedIsing.unitVec i) := by simp
      rw [h0]; simp [hne]; exact he i
    · subst hj; subst hq
      have : (QuotientAddGroup.mk (-TiltedIsing.unitVec i) : MatchingCylinderCube P) ≠ QuotientAddGroup.mk 0 := by
        intro h; apply hne; rw [QuotientAddGroup.mk_neg] at h; simpa using h
      have h0 : (QuotientAddGroup.mk (-TiltedIsing.unitVec i) : MatchingCylinderCube P) + QuotientAddGroup.mk (TiltedIsing.unitVec i) = QuotientAddGroup.mk 0 := by
        rw [← QuotientAddGroup.mk_add]; simp
      rw [h0]; simp [this]; exact he i

theorem adj_of {b b' : Bond} (h : TiltedIsing.PlaquetteAdj b b') (hne : matchingCylinderPlaquetteMk P b ≠ matchingCylinderPlaquetteMk P b') :
    (matchingCylinderPlaquetteGraph P).Adj (matchingCylinderPlaquetteMk P b) (matchingCylinderPlaquetteMk P b') := by
  refine ⟨hne, Or.inl ⟨b, b', rfl, rfl, h⟩⟩

theorem adj_AA {i j : Fin 3} (h : i ≠ j) : (matchingCylinderPlaquetteGraph P).Adj (Aq P i) (Aq P j) := by
  have := adj_of P (b := ((0,0,0), i)) (b' := ((0,0,0), j)) ⟨by simpa using h, 0, i, j, h, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    (fun h' => h (congrArg Prod.snd h'))
  exact this

theorem adj_AB {i j : Fin 3} (h : i ≠ j) : (matchingCylinderPlaquetteGraph P).Adj (Aq P i) (Bq P j) := by
  have := adj_of P (b := ((0,0,0), i)) (b' := (-TiltedIsing.unitVec j, j))
    ⟨fun h' => h (congrArg Prod.snd h'), -TiltedIsing.unitVec j, i, j, h,
      Or.inr (Or.inr (Or.inl (by simp))), Or.inr (Or.inl rfl)⟩
    (fun h' => h (congrArg Prod.snd h'))
  exact this

theorem boundary_connected (he : ∀ i, TiltedIsing.unitVec i ∉ matchingPeriodLattice P) :
    ((matchingCylinderPlaquetteGraph P).induce (matchingCylinderBoundary P (cubeFilling P))).Connected := by
  rw [boundary_eq P he]
  have hA : ∀ i, Aq P i ∈ {x | ∃ i, x = Aq P i ∨ x = Bq P i} := fun i => ⟨i, Or.inl rfl⟩
  have key : ∀ x : {x | ∃ i, x = Aq P i ∨ x = Bq P i}, ((matchingCylinderPlaquetteGraph P).induce {x | ∃ i, x = Aq P i ∨ x = Bq P i}).Reachable ⟨Aq P 0, hA 0⟩ x := by
    have hAr : ∀ i, ((matchingCylinderPlaquetteGraph P).induce {x | ∃ i, x = Aq P i ∨ x = Bq P i}).Reachable ⟨Aq P 0, hA 0⟩ ⟨Aq P i, hA i⟩ := by
      intro i
      by_cases h : (0 : Fin 3) = i
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (adj_AA P h)
    rintro ⟨x, i, rfl | rfl⟩
    · exact hAr i
    · have hij : i ≠ i + 1 := by fin_cases i <;> decide
      refine (hAr (i+1)).trans (SimpleGraph.Adj.reachable ?_)
      exact adj_AB P (Ne.symm hij) |>.symm.symm
  have : Nonempty {x | ∃ i, x = Aq P i ∨ x = Bq P i} := ⟨⟨Aq P 0, hA 0⟩⟩
  exact ⟨fun x y => (key x).symm.trans (key y)⟩

theorem boundary_nonempty (he : ∀ i, TiltedIsing.unitVec i ∉ matchingPeriodLattice P) :
    (matchingCylinderBoundary P (cubeFilling P)).Nonempty := by
  rw [boundary_eq P he]; exact ⟨Aq P 0, 0, Or.inl rfl⟩

theorem boundary_finite (he : ∀ i, TiltedIsing.unitVec i ∉ matchingPeriodLattice P) :
    (matchingCylinderBoundary P (cubeFilling P)).Finite := by
  rw [boundary_eq P he]
  refine (Set.finite_range (fun p : Fin 3 × Bool => if p.2 then Aq P p.1 else Bq P p.1)).subset ?_
  rintro x ⟨i, rfl | rfl⟩
  · exact ⟨(i, true), by simp⟩
  · exact ⟨(i, false), by simp⟩

theorem filling_finite : {q | cubeFilling P q = true}.Finite := by
  refine (Set.finite_singleton (QuotientAddGroup.mk 0 : MatchingCylinderCube P)).subset ?_
  intro q hq; simpa [cubeFilling] using hq

noncomputable def cubeContour (he : ∀ i, TiltedIsing.unitVec i ∉ matchingPeriodLattice P) :
    MatchingCylinderContour P where
  filling := cubeFilling P
  filling_finite := filling_finite P
  boundary_nonempty := boundary_nonempty P he
  boundary_finite := boundary_finite P he
  boundary_connected := boundary_connected P he


/-- The matching used: `colMatching 2 2 2`, lifted to the cylinder. -/
noncomputable abbrev Pm : PeriodicHoneycombMatching (diagonalLattice 2 2 2) :=
  (colMatching 2 2 2).lift_of_injective (quotientNeighbor_injective_positive 2 2 2)

/-- No unit vector is a period: all of `diagonalLattice 2 2 2` has even coordinates, while the
projections `(1,0), (0,1), (-1,-1)` of the unit vectors do not. -/
theorem unit_not_mem (i : Fin 3) : TiltedIsing.unitVec i ∉ matchingPeriodLattice Pm := by
  rintro ⟨t, ht⟩
  have hp := matchingPeriodHom_projection Pm t
  have h1 : diagProj (TiltedIsing.unitVec i) = t.val := by
    rw [← ht]; exact hp
  obtain ⟨p, hpt⟩ := t.2
  have h2 := diagonalPeriods_apply 2 2 2 p
  rw [hpt] at h2
  have h3 := diagProj_unitVec i
  rw [h1] at h3
  have e1 := congrArg Prod.fst h2
  have e2 := congrArg Prod.snd h2
  have f1 := congrArg Prod.fst h3
  have f2 := congrArg Prod.snd h3
  fin_cases i <;> simp at f1 f2 <;> simp at e1 e2 <;> omega

noncomputable def witness : MatchingCylinderContour Pm := cubeContour Pm unit_not_mem

/-- (1) contour predicate is the structure itself (finite, nonempty, connected boundary of
a finite filling); here the filling is the single cube class of the origin. -/
theorem witness_filling : {q | witness.filling q = true} = {QuotientAddGroup.mk 0} := by
  ext q; simp [witness, cubeContour, cubeFilling]

example : True := by
  obtain ⟨C, h⟩ := isingContourKernel_fillingGeometry
  have := (h 2 2 2 (colMatching 2 2 2) witness).1
  have := (h 2 2 2 (colMatching 2 2 2) witness).2.2.2.1
  trivial

example : True := by
  obtain ⟨β₀, B, c, h1, h2, h3, h⟩ := isingContourKernel_pathWeightBound_matchingCylinder
  obtain ⟨κ, hk0, hk1, hh⟩ := h β₀ le_rfl
  have := hh 2 2 2 (colMatching 2 2 2) {witness} {witness} subset_rfl ∅ (fun _ => true)
  have := hh 2 2 2 (colMatching 2 2 2) {witness} ∅ (Finset.empty_subset _) ∅ (fun _ => true)
  trivial

end CW
