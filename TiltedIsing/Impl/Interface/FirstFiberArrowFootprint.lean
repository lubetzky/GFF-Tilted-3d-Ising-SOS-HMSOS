-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberUniformReduction
public import TiltedIsing.Impl.Tetris.QuotientEstimatesNode

/-! # Required quotient arrows are physical footprint faces

See the proof of Proposition 3.23 [`prop:interface-first-fiber`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. Direction labels and every wall
level are retained when mapping the quotient arrow occurrences to the
oriented physical plaquette orbits of the reference graph.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Physical periods cannot identify different levels in a single column. -/
theorem physicalQuotient_eq_of_same_column (Q : FiniteTransverseQuotient)
    (c d : Cube) (hcol : squareOfCube c = squareOfCube d)
    (heq : (QuotientAddGroup.mk c : PhysicalQuotientCarrier Q) =
      QuotientAddGroup.mk d) : c = d := by
  obtain ⟨p, hp⟩ := (QuotientAddGroup.eq_iff_sub_mem).mp heq
  have ht : (p.val : Square) = 0 := by
    have hh := congrArg squareOfCube hp
    change (p.val : Square) = squareOfCube c - squareOfCube d at hh
    simpa [hcol] using hh
  have hp0 : p = 0 := Subtype.ext ht
  subst p
  have hz : c - d = 0 := by simpa using hp.symm
  exact sub_eq_zero.mp hz

/-- Choose the actual wall level of a directional reference arrow. -/
def quotientArrowFace (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
    (a : QuotientReferenceArrowOccurrence Q S) : OrientedReferenceFace :=
  let x := (quotientEdgeLift Q a.1).1
  let y := (quotientEdgeLift Q a.1).2
  let c : Cube := (x.1, x.2, min (S.val x) (S.val y) + a.2.val)
  ((c, ⟨a.1.2.val, by omega⟩), sosSpin S.val c)

/-- An arrow occurrence is a disagreement face of the actual reference. -/
theorem quotientArrowFace_mem (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) (a : QuotientReferenceArrowOccurrence Q S) :
    quotientArrowFace Q S a ∈ orientedReferenceFaces (sosSpin S.val) := by
  let x := (quotientEdgeLift Q a.1).1
  let y := (quotientEdgeLift Q a.1).2
  have hi := a.2.isLt
  have hn : (a.2.val : ℤ) < |S.val y - S.val x| := by
    have hc : (a.2.val : ℤ) < (Int.natAbs (S.val y - S.val x) : ℤ) := by
      exact_mod_cast hi
    simpa only [Int.natCast_natAbs] using hc
  have hy : y = x + quotientDirectionVector a.1.2 := rfl
  have he : squareOfCube ((quotientArrowFace Q S a).1.1 +
      TiltedIsing.unitVec (quotientArrowFace Q S a).1.2) = y := by
    rcases a with ⟨⟨v,j⟩, k⟩
    fin_cases j <;> simp [quotientArrowFace, quotientEdgeLift,
      quotientDirectionVector, squareOfCube, TiltedIsing.unitVec, Prod.add_def, x, y]
  constructor
  · change sosSpin S.val (quotientArrowFace Q S a).1.1 ≠
      sosSpin S.val ((quotientArrowFace Q S a).1.1 +
        TiltedIsing.unitVec (quotientArrowFace Q S a).1.2)
    have hz : ((quotientArrowFace Q S a).1.1 +
        TiltedIsing.unitVec (quotientArrowFace Q S a).1.2).2.2 =
        min (S.val x) (S.val y) + a.2.val := by
      rcases a with ⟨⟨v,j⟩,k⟩
      fin_cases j <;> simp [quotientArrowFace, TiltedIsing.unitVec, Prod.add_def, x, y]
    change decide ((quotientArrowFace Q S a).1.1.2.2 <
      S.val (squareOfCube (quotientArrowFace Q S a).1.1)) ≠
      decide (((quotientArrowFace Q S a).1.1 +
        TiltedIsing.unitVec (quotientArrowFace Q S a).1.2).2.2 <
        S.val (squareOfCube ((quotientArrowFace Q S a).1.1 +
          TiltedIsing.unitVec (quotientArrowFace Q S a).1.2)))
    rw [he, hz]
    change decide (min (S.val x) (S.val y) + (a.2.val : ℤ) < S.val x) ≠
      decide (min (S.val x) (S.val y) + (a.2.val : ℤ) < S.val y)
    by_cases h : S.val x ≤ S.val y
    · rw [abs_of_nonneg (by omega : 0 ≤ S.val y - S.val x)] at hn
      rw [min_eq_left h]
      have h₁ : ¬ S.val x + (a.2.val : ℤ) < S.val x := by omega
      have h₂ : S.val x + (a.2.val : ℤ) < S.val y := by omega
      simp [h₁,h₂]
    · rw [abs_of_nonpos (by omega : S.val y - S.val x ≤ 0)] at hn
      rw [min_eq_right (by omega : S.val y ≤ S.val x)]
      have h₁ : S.val y + (a.2.val : ℤ) < S.val x := by omega
      have h₂ : ¬ S.val y + (a.2.val : ℤ) < S.val y := by omega
      simp [h₁,h₂]
  · rfl

/-- Direction, base class and level are recoverable from a physical wall orbit. -/
theorem quotientArrowFace_orbit_injective (Q : FiniteTransverseQuotient)
    (S : QuotientPeriodicHeight Q) :
    Function.Injective (fun a : QuotientReferenceArrowOccurrence Q S =>
      quotientOrientedFace Q (quotientArrowFace Q S a)) := by
  intro a b hab
  have hc := congrArg (fun q : QuotientOrientedFace Q => quotientFaceColumn Q q) hab
  have hbase : a.1.1 = b.1.1 := by
    simpa [quotientFaceColumn, quotientOrientedFace, quotientArrowFace,
      quotientEdgeLift, squareOfCube, physicalQuotientColumn_mk,
      quotientSiteRepresentative_spec] using hc
  have hdir := congrArg (fun q : QuotientOrientedFace Q => q.1.2.val) hab
  have hedge : a.1 = b.1 := Prod.ext hbase (Fin.ext hdir)
  rcases a with ⟨e,k⟩
  rcases b with ⟨e',l⟩
  dsimp at hedge
  subst e'
  have hcubes := physicalQuotient_eq_of_same_column Q
    (quotientArrowFace Q S ⟨e,k⟩).1.1 (quotientArrowFace Q S ⟨e,l⟩).1.1 rfl
    (congrArg (fun q : QuotientOrientedFace Q => q.1.1) hab)
  have hlevel := congrArg (fun c : Cube => c.2.2) hcubes
  have hk : k = l := Fin.ext (by dsimp [quotientArrowFace] at hlevel; omega)
  subst l
  rfl

end
end TiltedIsing.Impl.Interface
