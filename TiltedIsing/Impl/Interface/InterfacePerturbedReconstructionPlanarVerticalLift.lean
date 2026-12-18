-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.FirstExit
import TiltedIsing.Impl.Tetris.QuotientInjectivity

/-! # No-bubble admissibility of an isolated vertical lift -/

public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris

private def spinPath (I : Cube → Bool) (s : Bool) (a b : Cube) : Prop :=
  Relation.ReflTransGen
    (fun x y => I x = s ∧ I y = s ∧ TiltedIsing.StarAdj x y) a b

private def spinTail (I : Cube → Bool) (s : Bool) (c : Cube) : Prop :=
  if s then InOccupiedLowerTail I c else InVacantUpperTail I c

private theorem spinTail_of_column_eq {I J : Cube → Bool} {s : Bool} {c : Cube}
    (he : ∀ z, I (c.1, c.2.1, z) = J (c.1, c.2.1, z)) (h : spinTail I s c) :
    spinTail J s c := by
  cases s <;> simp only [spinTail, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  all_goals
    obtain ⟨x, L, hx, hy, hc, htail⟩ := h
    refine ⟨x, L, hx, hy, hc, fun z hz => ?_⟩
    rw [← hx, ← hy, ← he, hx, hy]
    exact htail z hz

private theorem spinPath_copy_or_exit {I J : Cube → Bool} {s : Bool} {a b : Cube}
    (D : Set Square) (ha : squareOfCube a ∈ D) (p : spinPath I s a b)
    (hcopy : ∀ c, squareOfCube c ∈ D → I c = J c)
    (hexit : ∀ c d, squareOfCube c ∈ D → squareOfCube d ∉ D →
      TiltedIsing.StarAdj c d → I d = J d) :
    (squareOfCube b ∈ D ∧ spinPath J s a b) ∨
    ∃ d, squareOfCube d ∉ D ∧ J d = s ∧ spinPath J s a d := by
  unfold spinPath at p
  induction p with
  | refl => exact Or.inl ⟨ha, Relation.ReflTransGen.refl⟩
  | @tail c d _ hcd ih =>
      rcases ih with ⟨hc, hp⟩ | h
      · have hcs := (hcopy c hc).symm.trans hcd.1
        by_cases hd : squareOfCube d ∈ D
        · exact Or.inl ⟨hd, Relation.ReflTransGen.tail hp
            ⟨hcs, (hcopy d hd).symm.trans hcd.2.1, hcd.2.2⟩⟩
        · have hds := (hexit c d hc hd hcd.2.2).symm.trans hcd.2.1
          exact Or.inr ⟨d, hd, hds, Relation.ReflTransGen.tail hp ⟨hcs, hds, hcd.2.2⟩⟩
      · exact Or.inr h

/-- Isolating one lifted support preserves the full planar admissibility
test if its old spin fields agree on the copied columns and across their
exterior star edges. After first exit a path is already in an unchanged
column of the new SOS reference, where it can reach its own vertical tail
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). There is no restriction on the heights of changed cubes. -/
theorem interfacePerturbedPlanarVerticalLift_admissible_of_firstExit
    (I J : Cube → Bool) (D : Set Square) (h : Square → ℤ)
    (hI : PlaneNoBubble I)
    (hcopy : ∀ c, squareOfCube c ∈ D → I c = J c)
    (hout : ∀ c, squareOfCube c ∉ D → J c = sosSpin h c)
    (hexit : ∀ c d, squareOfCube c ∈ D → squareOfCube d ∉ D →
      TiltedIsing.StarAdj c d → I d = J d) :
    AdmissibleOneStep J := by
  have hcolCopy (x : Square) (hx : x ∈ D) : column I x = column J x := by
    funext z
    simpa [column, fiber, setCubeCoord] using hcopy (x.1, x.2, z) (by simpa [squareOfCube] using hx)
  have hcolOut (x : Square) (hx : x ∉ D) : column J x = column (sosSpin h) x := by
    funext z
    simpa [column, fiber, setCubeCoord] using hout (x.1, x.2, z) (by simpa [squareOfCube] using hx)
  have hTailOut (s : Bool) (c : Cube) (hc : squareOfCube c ∉ D) (hs : J c = s) :
      spinTail J s c := by
    have hbase := (hout c hc).symm.trans hs
    apply spinTail_of_column_eq
      (fun z => (hout (c.1, c.2.1, z) hc).symm)
    cases s
    · exact sosSpin_vacantTail h hbase
    · exact sosSpin_occupiedTail h hbase
  have hReach (s : Bool) (c : Cube) (hs : J c = s) :
      ∃ d, spinPath J s c d ∧ spinTail J s d := by
    by_cases hc : squareOfCube c ∈ D
    · have hsame := (hcopy c hc).trans hs
      have hold : ∃ d, spinPath I s c d ∧ spinTail I s d := by
        cases s
        · exact hI.2.2 c hsame
        · exact hI.2.1 c hsame
      obtain ⟨d, hp, ht⟩ := hold
      rcases spinPath_copy_or_exit D hc hp hcopy hexit with ⟨hd, hp'⟩ | ⟨e, he, hes, hp'⟩
      · exact ⟨d, hp', spinTail_of_column_eq (fun z => hcopy (d.1, d.2.1, z) hd) ht⟩
      · exact ⟨e, hp', hTailOut s e he hes⟩
    · exact ⟨c, Relation.ReflTransGen.refl, hTailOut s c hc hs⟩
  have hNB : PlaneNoBubble J := by
    refine ⟨?_, hReach true, hReach false⟩
    intro x
    by_cases hx : x ∈ D
    · exact hcolCopy x hx ▸ hI.1 x
    · exact (hcolOut x hx).symm ▸ sosSpin_hasVerticalEnds h x
  exact (admissibleOneStep_iff_planeNoBubble J).mpr
    ⟨hNB, quotientPlaneNoBubble_surfaceConnected J hNB⟩

end TiltedIsing.Impl.Interface
