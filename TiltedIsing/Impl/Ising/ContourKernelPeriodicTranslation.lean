-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalitySourceBridge
public import TiltedIsing.Impl.Ising.RestrictedGasReserve

import Mathlib.Tactic

/-! # Fixed translations of the periodic contour carrier

A translation is an element of the quotient cylinder, applied pointwise to contour plaquettes.
The zero-end filling translates with the contour; compatibility translates with the fixed
reference. This is the fixed quotient action in the covariance clause of
Proposition 6.25 [`prop:ising-contour-kernel`]. -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

def quotientPlaquetteTranslate {L : AddSubgroup Cube} (v : Cube)
    (p : MatchingCylinder.Plaquette L) : MatchingCylinder.Plaquette L :=
  (p.1 + QuotientAddGroup.mk v, p.2)

theorem quotientPlaquetteTranslate_mk {L : AddSubgroup Cube}
    (v c : Cube) (i : Fin 3) :
    quotientPlaquetteTranslate (L := L) v
        ((QuotientAddGroup.mk c : MatchingCylinder.CubeClass L), i) =
      ((QuotientAddGroup.mk (c + v) : MatchingCylinder.CubeClass L), i) := by
  simp [quotientPlaquetteTranslate, ← QuotientAddGroup.mk_add]

theorem project_translateBond {L : AddSubgroup Cube}
    (v : Cube) (b : Bond) :
    MatchingCylinder.project L (translateBond v b) =
      quotientPlaquetteTranslate v (MatchingCylinder.project L b) := by
  rcases b with ⟨c, i⟩
  rfl

theorem isingPlaquetteAdj_translate (v : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond v b) (translateBond v b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hinj : Function.Injective (translateBond v) := by
    intro x y hxy
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change (x + v, i) = (y + v, j) at hxy
    have hbase := congrArg (fun z : Bond => z.1) hxy
    have hdir := congrArg (fun z : Bond => z.2) hxy
    exact Prod.ext (add_right_cancel hbase) hdir
  refine ⟨fun heq => hne (hinj heq), c + v, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with h | h | h | h <;> subst b' <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]

theorem matchingCylinderAdjacent_translate
    {L : AddSubgroup Cube} (v : Cube)
    {p q : MatchingCylinder.Plaquette L} :
    MatchingCylinder.Adjacent L (quotientPlaquetteTranslate v p)
      (quotientPlaquetteTranslate v q) ↔
        MatchingCylinder.Adjacent L p q := by
  constructor
  · rintro ⟨b, b', hp, hq, hadj⟩
    refine ⟨translateBond (-v) b, translateBond (-v) b', ?_, ?_,
      isingPlaquetteAdj_translate (-v) hadj⟩
    · calc
        MatchingCylinder.project L (translateBond (-v) b) =
            quotientPlaquetteTranslate (-v) (MatchingCylinder.project L b) :=
              project_translateBond (-v) b
        _ = quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v p) := by rw [hp]
        _ = p := by cases p with | mk x i => simp [quotientPlaquetteTranslate, add_assoc]
    · calc
        MatchingCylinder.project L (translateBond (-v) b') =
            quotientPlaquetteTranslate (-v) (MatchingCylinder.project L b') :=
              project_translateBond (-v) b'
        _ = quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v q) := by rw [hq]
        _ = q := by cases q with | mk x i => simp [quotientPlaquetteTranslate, add_assoc]
  · rintro ⟨b, b', hp, hq, hadj⟩
    refine ⟨translateBond v b, translateBond v b', ?_, ?_,
      isingPlaquetteAdj_translate v hadj⟩
    · calc
        MatchingCylinder.project L (translateBond v b) =
            quotientPlaquetteTranslate v (MatchingCylinder.project L b) :=
              project_translateBond v b
        _ = quotientPlaquetteTranslate v p := by rw [hp]
    · calc
        MatchingCylinder.project L (translateBond v b') =
            quotientPlaquetteTranslate v (MatchingCylinder.project L b') :=
              project_translateBond v b'
        _ = quotientPlaquetteTranslate v q := by rw [hq]

theorem contourSectorHeight_add
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x y : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    contourSectorHeight n Θ₁ Θ₂ M (x + y) =
      contourSectorHeight n Θ₁ Θ₂ M x + contourSectorHeight n Θ₁ Θ₂ M y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_add]
  rw [contourSectorHeight_mk, contourSectorHeight_mk, contourSectorHeight_mk]
  simp [diagonalHeightFunction, Prod.add_def]
  ring

theorem quotientPlaquetteTranslate_cancel {L : AddSubgroup Cube}
    (v : Cube) (p : MatchingCylinder.Plaquette L) :
    quotientPlaquetteTranslate v (quotientPlaquetteTranslate (-v) p) = p := by
  rcases p with ⟨x, i⟩
  simp [quotientPlaquetteTranslate, sub_eq_add_neg, add_assoc]

theorem quotientPlaquetteTranslate_cancel_left {L : AddSubgroup Cube}
    (v : Cube) (p : MatchingCylinder.Plaquette L) :
    quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v p) = p := by
  rcases p with ⟨x, i⟩
  simp [quotientPlaquetteTranslate, sub_eq_add_neg, add_assoc]

theorem matchingCylinderGraphAdj_translate
    {L : AddSubgroup Cube} (v : Cube)
    {p q : MatchingCylinder.Plaquette L} :
    (MatchingCylinder.graph L).Adj (quotientPlaquetteTranslate v p)
        (quotientPlaquetteTranslate v q) ↔
      (MatchingCylinder.graph L).Adj p q := by
  simp only [MatchingCylinder.graph, SimpleGraph.fromRel_adj]
  have hinj : Function.Injective (quotientPlaquetteTranslate (L := L) v) := by
    intro x y hxy
    have h := congrArg (quotientPlaquetteTranslate (-v)) hxy
    simpa only [quotientPlaquetteTranslate_cancel_left] using h
  constructor
  · rintro ⟨hne, hrel | hrel⟩
    · refine ⟨fun heq => hne (congrArg (quotientPlaquetteTranslate (L := L) v) heq), Or.inl ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v).mp hrel
    · refine ⟨fun heq => hne (congrArg (quotientPlaquetteTranslate (L := L) v) heq), Or.inr ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v (p := q) (q := p)).mp hrel
  · rintro ⟨hne, hrel | hrel⟩
    · refine ⟨fun heq => hne (hinj heq), Or.inl ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v).mpr hrel
    · refine ⟨fun heq => hne (hinj heq), Or.inr ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v (p := q) (q := p)).mpr hrel

theorem project_translateBond_inverse {L : AddSubgroup Cube}
    (v : Cube) (b : Bond) :
    quotientPlaquetteTranslate v
      (MatchingCylinder.project L (translateBond (-v) b)) =
        MatchingCylinder.project L b := by
  rw [project_translateBond]
  exact quotientPlaquetteTranslate_cancel v (MatchingCylinder.project L b)

theorem project_translateBond_support_mem_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (S : Finset (MatchingCylinder.Plaquette
      (contourSectorLattice n Θ₁ Θ₂ M))) (b : Bond) :
    MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
        (translateBond (-v) b) ∈ S ↔
      MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b ∈
        S.map (matchingSectorPlaquetteTranslation M v).toEmbedding := by
  constructor
  · intro hb
    apply Finset.mem_map.mpr
    refine ⟨MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
      (translateBond (-v) b), hb, ?_⟩
    change quotientPlaquetteTranslate v
      (MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
        (translateBond (-v) b)) = _
    exact project_translateBond_inverse v b
  · intro hb
    rcases Finset.mem_map.mp hb with ⟨p, hp, hpeq⟩
    have hpEq : p = MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
        (translateBond (-v) b) := by
      apply (matchingSectorPlaquetteTranslation M v).injective
      calc
        matchingSectorPlaquetteTranslation M v p =
            MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b := hpeq
        _ = matchingSectorPlaquetteTranslation M v
            (MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
              (translateBond (-v) b)) := by
                change MatchingCylinder.project _ b =
                  quotientPlaquetteTranslate v
                    (MatchingCylinder.project _ (translateBond (-v) b))
                exact (project_translateBond_inverse v b).symm
    simpa [hpEq] using hp

@[expose] noncomputable def periodicContourTranslate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingSectorContour n Θ₁ Θ₂ M := by
  classical
  let L := contourSectorLattice n Θ₁ Θ₂ M
  let e := matchingSectorPlaquetteTranslation M v
  let S := γ.1.map e.toEmbedding
  refine ⟨S, ?_⟩
  have hnonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := γ.2.1
    exact ⟨e p, Finset.mem_map.mpr ⟨p, hp, rfl⟩⟩
  have hconnected : ((MatchingCylinder.graph L).induce (S : Set _)).Connected := by
    let eSub : {p // p ∈ γ.1} ≃ {p // p ∈ S} := {
      toFun := fun p => ⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun p => by
        refine ⟨e.symm p.1, ?_⟩
        rcases Finset.mem_map.mp p.2 with ⟨q, hq, hEq⟩
        have hq' : e.symm p.1 = q := by
          apply e.injective
          simpa using hEq.symm
        simpa [hq'] using hq
      left_inv := by intro p; apply Subtype.ext; simp
      right_inv := by
        intro p
        apply Subtype.ext
        exact e.apply_symm_apply p.1
    }
    let Giso : (MatchingCylinder.graph L).induce (γ.1 : Set _) ≃g
        (MatchingCylinder.graph L).induce (S : Set _) := {
      toEquiv := eSub
      map_rel_iff' := by
        intro p q
        change (MatchingCylinder.graph L).Adj (e p.1) (e q.1) ↔
          (MatchingCylinder.graph L).Adj p.1 q.1
        change (e p.1 ≠ e q.1 ∧
            (MatchingCylinder.Adjacent L (e p.1) (e q.1) ∨
              MatchingCylinder.Adjacent L (e q.1) (e p.1))) ↔
          (p.1 ≠ q.1 ∧
            (MatchingCylinder.Adjacent L p.1 q.1 ∨
              MatchingCylinder.Adjacent L q.1 p.1))
        constructor
        · rintro ⟨hne, hrel | hrel⟩
          · refine ⟨fun heq => hne (congrArg e heq), Or.inl ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := p.1) (q := q.1)).mp hrel
          · refine ⟨fun heq => hne (congrArg e heq), Or.inr ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := q.1) (q := p.1)).mp hrel
        · rintro ⟨hne, hrel | hrel⟩
          · refine ⟨fun heq => hne (e.injective heq), Or.inl ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := p.1) (q := q.1)).mpr hrel
          · refine ⟨fun heq => hne (e.injective heq), Or.inr ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := q.1) (q := p.1)).mpr hrel
    }
    exact Giso.connected_iff.mp (by simpa [L] using γ.2.2.1)
  have hfilling : ∃ τ, MatchingCylinder.IsZeroEndFilling
      (contourSectorHeight n Θ₁ Θ₂ M) S τ := by
    obtain ⟨H, hH⟩ := (MatchingCylinder.filling_spec γ).1
    let τ := fun x => MatchingCylinder.filling γ
      (x - QuotientAddGroup.mk v)
    refine ⟨τ, ?_⟩
    refine ⟨⟨H + |contourSectorHeight n Θ₁ Θ₂ M
      (QuotientAddGroup.mk v)|, ?_⟩, ?_⟩
    · intro x hx
      have hsum : contourSectorHeight n Θ₁ Θ₂ M
          (x - QuotientAddGroup.mk v) +
            contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk v) =
          contourSectorHeight n Θ₁ Θ₂ M x := by
        rw [← contourSectorHeight_add]
        simp
      have htriangle : |contourSectorHeight n Θ₁ Θ₂ M x| ≤
          |contourSectorHeight n Θ₁ Θ₂ M (x - QuotientAddGroup.mk v)| +
            |contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk v)| := by
        rw [← hsum]
        exact abs_add_le _ _
      have hlarge : H < |contourSectorHeight n Θ₁ Θ₂ M
          (x - QuotientAddGroup.mk v)| := by
        linarith
      exact hH (x - QuotientAddGroup.mk v) hlarge
    · intro b
      change τ (QuotientAddGroup.mk b.1) ≠
          τ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2)) ↔
        MatchingCylinder.project L b ∈ S
      have hfirst : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) -
          (QuotientAddGroup.mk v : MatchingCylinder.CubeClass L) =
          (QuotientAddGroup.mk (b.1 - v) : MatchingCylinder.CubeClass L) := by
        exact (map_sub (QuotientAddGroup.mk' L) b.1 v).symm
      have hsecond : (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) :
          MatchingCylinder.CubeClass L) -
          (QuotientAddGroup.mk v : MatchingCylinder.CubeClass L) =
          (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2) :
            MatchingCylinder.CubeClass L) := by
        calc
          (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) :
              MatchingCylinder.CubeClass L) - QuotientAddGroup.mk v =
            QuotientAddGroup.mk ((b.1 + TiltedIsing.unitVec b.2) - v) :=
              (map_sub (QuotientAddGroup.mk' L) _ _).symm
          _ = QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2) := by
            congr 1
            ext <;> simp [Prod.add_def] <;> abel
      dsimp [τ]
      have hend : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) +
          QuotientAddGroup.mk (TiltedIsing.unitVec b.2) =
            QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) := by simp
      rw [hend]
      rw [hfirst, hsecond]
      change MatchingCylinder.filling γ (QuotientAddGroup.mk (b.1 - v)) ≠
          MatchingCylinder.filling γ
            (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2)) ↔ _
      have hOld := (MatchingCylinder.filling_spec γ).2 (translateBond (-v) b)
      have hOld' : MatchingCylinder.filling γ (QuotientAddGroup.mk (b.1 - v)) ≠
          MatchingCylinder.filling γ
            (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2)) ↔
          MatchingCylinder.project L (translateBond (-v) b) ∈ γ.1 := by
        simpa [translateBond, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hOld
      rw [hOld']
      exact project_translateBond_support_mem_iff M v γ.1 b
  exact ⟨hnonempty, hconnected, hfilling⟩

theorem periodicContourTranslate_cancel
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    periodicContourTranslate M (-v)
      (periodicContourTranslate M v γ) = γ := by
  apply Subtype.ext
  ext p
  simp [periodicContourTranslate, Finset.mem_map,
    matchingSectorPlaquetteTranslation, quotientPlaquetteTranslate,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

theorem periodicContourTranslate_cancel_rev
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    periodicContourTranslate M v
      (periodicContourTranslate M (-v) γ) = γ := by
  apply Subtype.ext
  ext p
  simp [periodicContourTranslate, Finset.mem_map,
    matchingSectorPlaquetteTranslation, quotientPlaquetteTranslate,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

theorem periodicContourTranslate_mass
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinder.mass (periodicContourTranslate M v γ) =
      MatchingCylinder.mass γ := by
  simp [MatchingCylinder.mass, periodicContourTranslate]

/-- A fixed physical representative induces a bijection of the periodic contour carrier. The
inverse translates by the opposite quotient vector. -/
@[expose] noncomputable def periodicContourTranslateEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube) :
    MatchingSectorContour n Θ₁ Θ₂ M ≃ MatchingSectorContour n Θ₁ Θ₂ M where
  toFun := periodicContourTranslate M v
  invFun := periodicContourTranslate M (-v)
  left_inv := periodicContourTranslate_cancel M v
  right_inv := by
    intro γ
    simpa [neg_neg] using periodicContourTranslate_cancel M (-v) γ

/-- The reference field translated by a fixed quotient displacement. -/
@[expose] def periodicReferenceTranslate
    {L : AddSubgroup Cube} (g : MatchingCylinder.CubeClass L)
    (reference : MatchingCylinder.CubeClass L → Bool) :
    MatchingCylinder.CubeClass L → Bool :=
  fun x => reference (x - g)

/-- The quotient cube translation corresponding to a fixed vector in the periodic carrier. -/
@[expose] def periodicCubeTranslate
    {L : AddSubgroup Cube} (g : MatchingCylinder.CubeClass L)
    (x : MatchingCylinder.CubeClass L) : MatchingCylinder.CubeClass L := x + g

/-- Quotient translations act bijectively on cube sites. -/
@[expose] def periodicCubeTranslateEquiv
    {L : AddSubgroup Cube} (g : MatchingCylinder.CubeClass L) :
    MatchingCylinder.CubeClass L ≃ MatchingCylinder.CubeClass L where
  toFun := periodicCubeTranslate g
  invFun := periodicCubeTranslate (-g)
  left_inv x := by simp [periodicCubeTranslate, add_assoc]
  right_inv x := by simp [periodicCubeTranslate, add_assoc]

/-- A fixed quotient translation identifies Boolean assignments on a finite window with
assignments on its translated image. -/
@[expose] noncomputable def periodicWindowEquiv
    {L : AddSubgroup Cube} (g : MatchingCylinder.CubeClass L)
    (A : Finset (MatchingCylinder.CubeClass L)) :
    (A → Bool) ≃
      (A.map (periodicCubeTranslateEquiv g).toEmbedding → Bool) where
  toFun σ := fun y => σ ⟨(periodicCubeTranslateEquiv g).symm y.1, by
    rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    have hxy' : periodicCubeTranslateEquiv g x = y.1 := hxy
    have hinv : (periodicCubeTranslateEquiv g).symm y.1 = x := by
      rw [← hxy']
      simp
    simpa [hinv] using hx⟩
  invFun τ := fun x => τ ⟨periodicCubeTranslateEquiv g x.1,
    Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  left_inv := by
    intro σ
    funext x
    simp
  right_inv := by
    intro τ
    funext y
    rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    have hy : (⟨periodicCubeTranslateEquiv g x,
        Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩ :
          A.map (periodicCubeTranslateEquiv g).toEmbedding) = y :=
      Subtype.ext hxy
    subst y
    simp

/-! ## Quotient contour translations and parity data -/

/-- Translation of a quotient contour by any fixed element of the periodic cylinder. A lift is
chosen only to use the bond-level realization of the quotient plaquette action. -/
@[expose] noncomputable def periodicContourTranslateBy
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) : MatchingSectorContour n Θ₁ Θ₂ M :=
  periodicContourTranslate M
    (Classical.choose (QuotientAddGroup.mk_surjective g)) γ

/-- Translation of a contour by a quotient element is an equivalence, with inverse translation
by its negative. -/
@[expose] noncomputable def periodicContourTranslateByEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    MatchingSectorContour n Θ₁ Θ₂ M ≃ MatchingSectorContour n Θ₁ Θ₂ M := by
  let v := Classical.choose (QuotientAddGroup.mk_surjective g)
  exact periodicContourTranslateEquiv M v

/-- The selected zero-end filling translates by the same quotient displacement as its contour. -/
theorem periodicContourTranslate_filling
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (x : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    filling (periodicContourTranslate M v γ) x =
      filling γ (x - QuotientAddGroup.mk v) := by
  let L := contourSectorLattice n Θ₁ Θ₂ M
  let τ : MatchingCylinder.CubeClass L → Bool :=
    fun q => filling γ (q - QuotientAddGroup.mk v)
  have hτ : IsZeroEndFilling (contourSectorHeight n Θ₁ Θ₂ M)
      (periodicContourTranslate M v γ).val τ := by
    obtain ⟨H, hH⟩ := (filling_spec γ).1
    refine ⟨⟨H + |contourSectorHeight n Θ₁ Θ₂ M
      (QuotientAddGroup.mk v)|, ?_⟩, ?_⟩
    · intro q hq
      have hsum : contourSectorHeight n Θ₁ Θ₂ M
          (q - QuotientAddGroup.mk v) +
            contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk v) =
          contourSectorHeight n Θ₁ Θ₂ M q := by
        rw [← contourSectorHeight_add]
        simp
      have htriangle : |contourSectorHeight n Θ₁ Θ₂ M q| ≤
          |contourSectorHeight n Θ₁ Θ₂ M
            (q - QuotientAddGroup.mk v)| +
              |contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk v)| := by
        rw [← hsum]
        exact abs_add_le _ _
      have hlarge : H < |contourSectorHeight n Θ₁ Θ₂ M
          (q - QuotientAddGroup.mk v)| := by
        linarith
      exact hH (q - QuotientAddGroup.mk v) hlarge
    · intro b
      change τ (QuotientAddGroup.mk b.1) ≠
          τ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2)) ↔
        MatchingCylinder.project L b ∈ (periodicContourTranslate M v γ).val
      have hfirst : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) -
          QuotientAddGroup.mk v =
          (QuotientAddGroup.mk (b.1 - v) : MatchingCylinder.CubeClass L) := by
        exact (map_sub (QuotientAddGroup.mk' L) b.1 v).symm
      have hsecond : (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) :
          MatchingCylinder.CubeClass L) - QuotientAddGroup.mk v =
          (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2) :
            MatchingCylinder.CubeClass L) := by
        calc
          (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) :
              MatchingCylinder.CubeClass L) - QuotientAddGroup.mk v =
            QuotientAddGroup.mk ((b.1 + TiltedIsing.unitVec b.2) - v) :=
              (map_sub (QuotientAddGroup.mk' L) _ _).symm
          _ = QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2) := by
            congr 1
            ext <;> simp [Prod.add_def] <;> abel
      dsimp [τ]
      have hend : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) +
          QuotientAddGroup.mk (TiltedIsing.unitVec b.2) =
            QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) := by simp
      rw [hend, hfirst, hsecond]
      change filling γ (QuotientAddGroup.mk (b.1 - v)) ≠
          filling γ (QuotientAddGroup.mk
            (b.1 - v + TiltedIsing.unitVec b.2)) ↔ _
      have hOld := (filling_spec γ).2 (translateBond (-v) b)
      have hOld' : filling γ (QuotientAddGroup.mk (b.1 - v)) ≠
          filling γ (QuotientAddGroup.mk
            (b.1 - v + TiltedIsing.unitVec b.2)) ↔
          MatchingCylinder.project L (translateBond (-v) b) ∈ γ.val := by
        simpa [translateBond, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hOld
      rw [hOld']
      exact project_translateBond_support_mem_iff M v γ.val b
  have hfill := matchingSectorFilling_unique n Θ₁ Θ₂ M
    (periodicContourTranslate M v γ).val
    (filling (periodicContourTranslate M v γ)) τ
    (filling_spec (periodicContourTranslate M v γ)) hτ
  exact congrArg (fun f => f x) hfill

/-- The reference disagreement plaquettes translate with the quotient field. -/
theorem periodicReferenceDisagreement_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (reference : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    matchingSectorReferenceDisagreementPlaquettes
        (periodicReferenceTranslate (QuotientAddGroup.mk v) reference) =
      (matchingSectorReferenceDisagreementPlaquettes reference).image
        (matchingSectorPlaquetteTranslation M v) := by
  ext p
  rcases p with ⟨x, i⟩
  change periodicReferenceTranslate (QuotientAddGroup.mk v) reference x ≠
      periodicReferenceTranslate (QuotientAddGroup.mk v) reference
        (x + QuotientAddGroup.mk (TiltedIsing.unitVec i)) ↔
    ∃ q ∈ matchingSectorReferenceDisagreementPlaquettes reference,
      matchingSectorPlaquetteTranslation M v q = (x, i)
  constructor
  · intro hp
    refine ⟨(x - QuotientAddGroup.mk v, i), ?_, ?_⟩
    · change reference (x - QuotientAddGroup.mk v) ≠
        reference ((x - QuotientAddGroup.mk v) +
          QuotientAddGroup.mk (TiltedIsing.unitVec i))
      have harg : (x + QuotientAddGroup.mk (TiltedIsing.unitVec i)) -
          QuotientAddGroup.mk v =
          (x - QuotientAddGroup.mk v) +
            QuotientAddGroup.mk (TiltedIsing.unitVec i) := by abel
      simpa [periodicReferenceTranslate, harg] using hp
    · apply Prod.ext
      · simp [matchingSectorPlaquetteTranslation, sub_add_cancel]
      · rfl
  · rintro ⟨⟨y, j⟩, hy, hxy⟩
    have hj : j = i := congrArg Prod.snd hxy
    have hyx : y = x - QuotientAddGroup.mk v := by
      have hbase := congrArg Prod.fst hxy
      change y + QuotientAddGroup.mk v = x at hbase
      calc
        y = (y + QuotientAddGroup.mk v) - QuotientAddGroup.mk v := by abel
        _ = x - QuotientAddGroup.mk v := by rw [hbase]
    subst y
    subst j
    change reference (x - QuotientAddGroup.mk v) ≠
      reference ((x + QuotientAddGroup.mk (TiltedIsing.unitVec i)) -
        QuotientAddGroup.mk v)
    have harg : (x + QuotientAddGroup.mk (TiltedIsing.unitVec i)) -
        QuotientAddGroup.mk v =
        (x - QuotientAddGroup.mk v) +
          QuotientAddGroup.mk (TiltedIsing.unitVec i) := by abel
    change reference (x - QuotientAddGroup.mk v) ≠
      reference ((x - QuotientAddGroup.mk v) +
        QuotientAddGroup.mk (TiltedIsing.unitVec i)) at hy
    simpa [periodicReferenceTranslate, harg] using hy

/-- Reference compatibility is preserved by the contour and interface translations. -/
theorem periodicContourTranslate_compatible_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (reference : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourCompatibleWithReference
        (periodicReferenceTranslate (QuotientAddGroup.mk v) reference)
        (periodicContourTranslate M v γ) ↔
      matchingSectorContourCompatibleWithReference reference γ := by
  unfold matchingSectorContourCompatibleWithReference
  rw [periodicReferenceDisagreement_translate]
  let e := matchingSectorPlaquetteTranslation M v
  constructor
  · intro hbad
    rintro ⟨p, hp, q, hq, hrel⟩
    apply hbad
    refine ⟨e p, Finset.mem_map.mpr ⟨p, hp, rfl⟩,
      e q, Set.mem_image_of_mem e hq, ?_⟩
    rcases hrel with hEq | hAdj
    · exact Or.inl (congrArg e hEq)
    · exact Or.inr ((matchingCylinderGraphAdj_translate
        (L := contourSectorLattice n Θ₁ Θ₂ M) v).mpr hAdj)
  · intro hbad
    rintro ⟨p, hp, q, hq, hrel⟩
    rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
    rcases hq with ⟨q₀, hq₀, rfl⟩
    apply hbad
    refine ⟨p₀, hp₀, q₀, hq₀, ?_⟩
    rcases hrel with hEq | hAdj
    · exact Or.inl (e.injective hEq)
    · exact Or.inr ((matchingCylinderGraphAdj_translate
        (L := contourSectorLattice n Θ₁ Θ₂ M) v).mp hAdj)

/-- Quotient distance is invariant under simultaneous fixed translation. -/
theorem matchingCylinderDistanceWithin_translate_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (g x y : MatchingCylinderCube
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)))
    (r : ℕ) :
    matchingCylinderDistanceWithin (periodicCubeTranslate g x)
      (periodicCubeTranslate g y) r ↔ matchingCylinderDistanceWithin x y r := by
  have hsub : periodicCubeTranslate g x - periodicCubeTranslate g y = x - y := by
    simp only [periodicCubeTranslate]
    abel
  simp only [matchingCylinderDistanceWithin]
  constructor
  · rintro ⟨d, hd, h₁, h₂, h₃⟩
    rw [hsub] at hd
    exact ⟨d, hd, h₁, h₂, h₃⟩
  · rintro ⟨d, hd, h₁, h₂, h₃⟩
    rw [hsub]
    exact ⟨d, hd, h₁, h₂, h₃⟩

/-- The periodic local contour neighborhood translates with the observed quotient window. -/
theorem matchingSectorWindowNeighborhood_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
    (A : Finset (MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (r : ℕ) :
    matchingSectorWindowNeighborhood n Θ₁ Θ₂ M
        (A.map (periodicCubeTranslateEquiv g).toEmbedding) r =
      periodicCubeTranslate g ''
        matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r := by
  ext x
  constructor
  · rintro ⟨a, ha, hxa⟩
    rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    have hxa' : matchingCylinderDistanceWithin x
        (periodicCubeTranslate g a₀) r := by
      change matchingCylinderDistanceWithin x (periodicCubeTranslate g a₀) r
      exact hxa
    have hxa'' : matchingCylinderDistanceWithin
        (periodicCubeTranslate (-g) x) a₀ r := by
      have hdist := (matchingCylinderDistanceWithin_translate_iff M (-g) x
        (periodicCubeTranslate g a₀) r).mpr hxa'
      have hcancel : periodicCubeTranslate (-g) (periodicCubeTranslate g a₀) = a₀ := by
        simp [periodicCubeTranslate]
      rw [← hcancel]
      exact hdist
    refine ⟨periodicCubeTranslate (-g) x, ?_, ?_⟩
    · exact ⟨a₀, ha₀, hxa''⟩
    · simp [periodicCubeTranslate]
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨a, ha, hya⟩
    refine ⟨periodicCubeTranslate g a,
      Finset.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    exact (matchingCylinderDistanceWithin_translate_iff M g y a r).mpr hya

/-- The support boundary of the translated contour is the translated quotient boundary. -/
theorem periodicContourTranslate_boundary
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingCylinderBoundary
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        (filling (periodicContourTranslate M v γ)) =
      (matchingSectorPlaquetteTranslation M v) ''
        matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (filling γ) := by
  rw [matchingSector_boundary_eq n Θ₁ Θ₂ M (periodicContourTranslate M v γ),
    matchingSector_boundary_eq n Θ₁ Θ₂ M γ]
  have hsupport : (periodicContourTranslate M v γ).val =
      γ.val.map (matchingSectorPlaquetteTranslation M v).toEmbedding := rfl
  rw [hsupport]
  ext p
  simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_map,
    Function.Embedding.coeFn_mk]

/-- The filled region of a quotient contour translates with its filling and boundary. -/
theorem periodicContourTranslate_region
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingCylinderContourRegion (matchingSectorGeometricContour n Θ₁ Θ₂ M
        (periodicContourTranslate M v γ)) =
      periodicCubeTranslate (QuotientAddGroup.mk v) ''
        matchingCylinderContourRegion
          (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := by
  let g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) :=
    QuotientAddGroup.mk v
  have hfill :
      {x | filling (periodicContourTranslate M v γ) x = true} =
        periodicCubeTranslate g '' {x | filling γ x = true} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨periodicCubeTranslate (-g) x, ?_, ?_⟩
      · have harg : x - QuotientAddGroup.mk v = periodicCubeTranslate (-g) x := by
          simp [g, periodicCubeTranslate, sub_eq_add_neg]
        simpa [g, harg, periodicContourTranslate_filling] using hx
      · simp [periodicCubeTranslate, add_assoc]
    · rintro ⟨y, hy, hxy⟩
      have hbase : periodicCubeTranslate (-g) x = y := by
        have h := congrArg (periodicCubeTranslate (-g)) hxy
        simpa [periodicCubeTranslate] using h.symm
      rw [periodicContourTranslate_filling]
      have harg : x - QuotientAddGroup.mk v = y := by
        calc
          x - QuotientAddGroup.mk v = periodicCubeTranslate (-g) x := by
            simp [g, periodicCubeTranslate, sub_eq_add_neg]
          _ = y := hbase
      rw [harg]
      exact hy
  let oldBoundary := matchingCylinderBoundary
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (filling γ)
  let newBoundary := matchingCylinderBoundary
    (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
    (filling (periodicContourTranslate M v γ))
  have hboundary : newBoundary =
      (matchingSectorPlaquetteTranslation M v) '' oldBoundary := by
    simpa [newBoundary, oldBoundary] using periodicContourTranslate_boundary M v γ
  have hanchors :
      {x : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) |
        ∃ p ∈ newBoundary, x = p.1} =
        periodicCubeTranslate g ''
          {x : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) |
            ∃ p ∈ oldBoundary, x = p.1} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p ∈ (matchingSectorPlaquetteTranslation M v) '' oldBoundary := by
        rw [← hboundary]
        exact hp
      rcases (Set.mem_image _ _ _).mp hp' with ⟨q, hq, hqp⟩
      refine ⟨q.1, ⟨q, hq, rfl⟩, ?_⟩
      have hbase := congrArg Prod.fst hqp
      simpa [g, periodicCubeTranslate, matchingSectorPlaquetteTranslation] using hbase
    · rintro ⟨y, ⟨q, hq, rfl⟩, hxy⟩
      refine ⟨matchingSectorPlaquetteTranslation M v q, ?_, ?_⟩
      · rw [hboundary]
        exact (Set.mem_image _ _ _).mpr ⟨q, hq, rfl⟩
      · simpa [g, periodicCubeTranslate, matchingSectorPlaquetteTranslation] using hxy.symm
  change
    ({x | filling (periodicContourTranslate M v γ) x = true} ∪
      {x | ∃ p ∈ newBoundary, x = p.1}) =
    periodicCubeTranslate g ''
      ({x | filling γ x = true} ∪ {x | ∃ p ∈ oldBoundary, x = p.1})
  rw [hfill, Set.image_union, hanchors]

/-- The enlarged contour support and its unit neighborhood translate together. -/
theorem periodicContourTranslate_hat
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourHat n Θ₁ Θ₂ M (periodicContourTranslate M v γ) =
      periodicCubeTranslate (QuotientAddGroup.mk v) ''
        matchingSectorContourHat n Θ₁ Θ₂ M γ := by
  let g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) :=
    QuotientAddGroup.mk v
  unfold matchingSectorContourHat
  rw [periodicContourTranslate_region]
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hxy⟩
    refine ⟨periodicCubeTranslate (-g) x, ⟨z, hz, ?_⟩, ?_⟩
    · have hxy' : matchingCylinderDistanceWithin x
        (periodicCubeTranslate g z) 1 := by
          change matchingCylinderDistanceWithin x
            (periodicCubeTranslate (QuotientAddGroup.mk v) z) 1
          rw [hzy]
          exact hxy
      have hdist := (matchingCylinderDistanceWithin_translate_iff M (-g) x
        (periodicCubeTranslate g z) 1).mpr hxy'
      have hcancel : periodicCubeTranslate (-g) (periodicCubeTranslate g z) = z := by
        simp [periodicCubeTranslate]
        abel
      rw [← hcancel]
      exact hdist
    · simp [periodicCubeTranslate]
      abel
  · rintro ⟨x₀, ⟨y, hy, hxy⟩, rfl⟩
    refine ⟨periodicCubeTranslate g y, Set.mem_image_of_mem _ hy, ?_⟩
    exact (matchingCylinderDistanceWithin_translate_iff M g x₀ y 1).mpr hxy

def matchingSectorUrsellTupleTranslate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    MatchingSectorUrsellTuple n Θ₁ Θ₂ M :=
  ⟨K.1, fun i => periodicContourTranslate M v (K.2 i)⟩

def matchingSectorUrsellTupleTranslateEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube) :
    MatchingSectorUrsellTuple n Θ₁ Θ₂ M ≃ MatchingSectorUrsellTuple n Θ₁ Θ₂ M where
  toFun := matchingSectorUrsellTupleTranslate M v
  invFun := matchingSectorUrsellTupleTranslate M (-v)
  left_inv K := by
    rcases K with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → MatchingSectorContour n Θ₁ Θ₂ M =>
      (⟨k, ys⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M))
    funext i
    exact periodicContourTranslate_cancel M v (xs i)
  right_inv K := by
    rcases K with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → MatchingSectorContour n Θ₁ Θ₂ M =>
      (⟨k, ys⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M))
    funext i
    exact periodicContourTranslate_cancel_rev M v (xs i)

theorem matchingSectorContourIncompatible_translate_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ δ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinder.Incompatible (periodicContourTranslate M v γ)
        (periodicContourTranslate M v δ) ↔
      MatchingCylinder.Incompatible γ δ := by
  change (∃ p ∈ (periodicContourTranslate M v γ).1,
      ∃ q ∈ (periodicContourTranslate M v δ).1,
        p = q ∨ (MatchingCylinder.graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj p q) ↔ _
  constructor
  · rintro ⟨p, hp, q, hq, hpq | hpq⟩
    · rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      exact ⟨p₀, hp₀, q₀, hq₀, Or.inl (by
        apply (matchingSectorPlaquetteTranslation M v).injective
        assumption)⟩
    · rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      exact ⟨p₀, hp₀, q₀, hq₀, Or.inr
        ((matchingCylinderGraphAdj_translate (L := contourSectorLattice n Θ₁ Θ₂ M) v).mp hpq)⟩
  · rintro ⟨p, hp, q, hq, hpq | hpq⟩
    · exact ⟨matchingSectorPlaquetteTranslation M v p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        matchingSectorPlaquetteTranslation M v q,
        Finset.mem_map.mpr ⟨q, hq, rfl⟩,
        Or.inl (congrArg (matchingSectorPlaquetteTranslation M v) hpq)⟩
    · exact ⟨matchingSectorPlaquetteTranslation M v p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        matchingSectorPlaquetteTranslation M v q,
        Finset.mem_map.mpr ⟨q, hq, rfl⟩,
        Or.inr ((matchingCylinderGraphAdj_translate
          (L := contourSectorLattice n Θ₁ Θ₂ M) v).mpr hpq)⟩

/-- Translation of the fixed-reference and enlarged-window restrictions is a bijection of the
finite local contour carrier. This is the finite-law carrier equivalence for quotient
translations (Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedInterfaceLocalContours_translate_mem_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
    (reference : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (r : ℕ) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
        (periodicReferenceTranslate g reference)
        (A.map (periodicCubeTranslateEquiv g).toEmbedding) r ↔
      (periodicContourTranslateByEquiv M g).symm γ ∈
        matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r := by
  classical
  let v := Classical.choose (QuotientAddGroup.mk_surjective g)
  have hrep : (QuotientAddGroup.mk v :
      MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = g :=
    Classical.choose_spec (QuotientAddGroup.mk_surjective g)
  let e := periodicContourTranslateEquiv M v
  have hEquiv : e = periodicContourTranslateByEquiv M g := by
    rfl
  have hnear : ∀ γ : MatchingSectorContour n Θ₁ Θ₂ M,
      matchingSectorContourHat n Θ₁ Θ₂ M (e γ) ⊆
          matchingSectorWindowNeighborhood n Θ₁ Θ₂ M
            (A.map (periodicCubeTranslateEquiv g).toEmbedding) r ↔
        matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
          matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r := by
    intro γ
    change matchingSectorContourHat n Θ₁ Θ₂ M
        (periodicContourTranslate M v γ) ⊆ _ ↔ _
    rw [periodicContourTranslate_hat M v γ]
    rw [hrep]
    rw [matchingSectorWindowNeighborhood_translate M g A r]
    have hsubset :
        periodicCubeTranslate g '' matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
            periodicCubeTranslate g ''
              matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r ↔
          matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
            matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r := by
      constructor
      · intro h x hx
        have hmem : periodicCubeTranslate g x ∈
            periodicCubeTranslate g '' matchingSectorContourHat n Θ₁ Θ₂ M γ :=
          ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hxy⟩ := h hmem
        have hyx : y = x := (periodicCubeTranslateEquiv g).injective hxy
        simpa [hyx] using hy
      · intro h x hx
        rcases hx with ⟨y, hy, rfl⟩
        exact ⟨y, h hy, rfl⟩
    simpa [hrep] using hsubset
  have hcompat : ∀ γ : MatchingSectorContour n Θ₁ Θ₂ M,
      matchingSectorContourCompatibleWithReference
        (periodicReferenceTranslate g reference) (e γ) ↔
      matchingSectorContourCompatibleWithReference reference γ := by
    intro γ
    change matchingSectorContourCompatibleWithReference
        (periodicReferenceTranslate g reference)
        (periodicContourTranslate M v γ) ↔ _
    simpa [hrep] using periodicContourTranslate_compatible_iff M v reference γ
  have hbase : ∀ γ : MatchingSectorContour n Θ₁ Θ₂ M,
      γ ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r ↔
        e γ ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M
          (A.map (periodicCubeTranslateEquiv g).toEmbedding) r := by
    intro γ
    rw [mem_matchingSectorLocalContourFinset,
      mem_matchingSectorLocalContourFinset]
    simpa [matchingSectorLocalContours] using (hnear γ).symm
  have hmem : γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      (periodicReferenceTranslate g reference)
      (A.map (periodicCubeTranslateEquiv g).toEmbedding) r ↔
      e.symm γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r := by
    simp only [matchingSectorFixedInterfaceLocalContours, Finset.mem_filter]
    constructor
    · rintro ⟨hlocal, hcompatible⟩
      refine ⟨?_, ?_⟩
      · exact (hbase (e.symm γ)).mpr (by simpa using hlocal)
      · exact (hcompat (e.symm γ)).mp (by simpa using hcompatible)
    · rintro ⟨hlocal, hcompatible⟩
      refine ⟨?_, ?_⟩
      · simpa using (hbase (e.symm γ)).mp hlocal
      · simpa using (hcompat (e.symm γ)).mpr hcompatible
  simpa [hEquiv] using hmem

/-- The periodic fixed-reference finite spin-window law is covariant under each fixed quotient
translation. The local contour bijection preserves activities, hard-core compatibility, and the
parity reconstruction (Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalWindowPMF_map_translate
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (r : ℕ)
    (g : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    (matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M reference A r).map
        (periodicWindowEquiv g A) =
      matchingSectorFixedReferenceLocalWindowPMF β n Θ₁ Θ₂ M
        (periodicReferenceTranslate g reference)
        (A.map (periodicCubeTranslateEquiv g).toEmbedding) r := by
  classical
  let v := Classical.choose (QuotientAddGroup.mk_surjective g)
  have hrep : (QuotientAddGroup.mk v :
      MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = g :=
    Classical.choose_spec (QuotientAddGroup.mk_surjective g)
  let e := periodicContourTranslateEquiv M v
  let eCube := periodicCubeTranslateEquiv g
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let UFin := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let VFin := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
    (periodicReferenceTranslate g reference)
    (A.map (periodicCubeTranslateEquiv g).toEmbedding) r
  let π := ContourGas.finiteLaw
    (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) z UFin
  let ρ := ContourGas.finiteLaw
    (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) z VFin
  have hallowed : ∀ γ : MatchingSectorContour n Θ₁ Θ₂ M,
      γ ∈ (UFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)) ↔
        e γ ∈ (VFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)) := by
    intro γ
    have hmem := matchingSectorFixedInterfaceLocalContours_translate_mem_iff
      M g reference A r (e γ)
    have hEq : e = periodicContourTranslateByEquiv M g := by rfl
    rw [← hEq] at hmem
    simpa using hmem.symm
  have hcompatible : ∀ γ δ : MatchingSectorContour n Θ₁ Θ₂ M,
      ContourGas.Compatible
          (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)) γ δ ↔
        ContourGas.Compatible
          (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)) (e γ) (e δ) := by
    intro γ δ
    change ¬ MatchingCylinder.Incompatible γ δ ↔
      ¬ MatchingCylinder.Incompatible (e γ) (e δ)
    have hinc := matchingSectorContourIncompatible_translate_iff M v γ δ
    exact (not_congr hinc).symm
  have hactivity : ∀ γ : MatchingSectorContour n Θ₁ Θ₂ M, z γ = z (e γ) := by
    intro γ
    change contourBoltzmannActivity β γ =
      contourBoltzmannActivity β (periodicContourTranslate M v γ)
    apply Subtype.ext
    change Real.exp (-β * (MatchingCylinder.mass γ : ℝ)) =
      Real.exp (-β *
        (MatchingCylinder.mass (periodicContourTranslate M v γ) : ℝ))
    congr 1
    rw [periodicContourTranslate_mass M v γ]
  have hobserve : ∀ F : ContourGas.GasAllowedFamily
        (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M))
        (UFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)),
      periodicWindowEquiv g A
          (fun x : A => matchingSectorReconstructSpin reference F.val.val x.1) =
        (fun y : A.map (periodicCubeTranslateEquiv g).toEmbedding =>
          matchingSectorReconstructSpin (periodicReferenceTranslate g reference)
            ((gasAllowedFamilyEquiv
              (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M))
              (H := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M))
              (L := (UFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
              (M := (VFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
              e hallowed hcompatible F).val.val) y.1) := by
    intro F
    let X := F.val.val
    let Y := (gasAllowedFamilyEquiv
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (H := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (L := (UFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
      (M := (VFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
      e hallowed hcompatible F).val.val
    have hfamily : Y = X.map e.toEmbedding := by
      change Equiv.finsetCongr e X = X.map e.toEmbedding
      exact Equiv.finsetCongr_apply e X
    funext y
    rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    have hy : (⟨eCube x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩ :
        A.map (periodicCubeTranslateEquiv g).toEmbedding) = y := Subtype.ext hxy
    subst y
    have hfilter :
        Y.filter (fun γ => filling γ (eCube x) = true) =
          (X.filter (fun γ => filling γ x = true)).map e.toEmbedding := by
      calc
        _ = (X.map e.toEmbedding).filter (fun γ => filling γ (eCube x) = true) := by
          rw [hfamily]
        _ = (X.filter (fun γ => filling (e γ) (eCube x) = true)).map
              e.toEmbedding := Finset.filter_map
        _ = _ := by
          congr 1
          apply Finset.filter_congr
          intro γ hγ
          change filling (periodicContourTranslate M v γ)
            (periodicCubeTranslate g x) = true ↔ filling γ x = true
          rw [periodicContourTranslate_filling]
          simp [periodicCubeTranslate, hrep]
    have hcount :
        (X.filter (fun γ => filling γ x = true)).card =
          (Y.filter (fun γ => filling γ (eCube x) = true)).card := by
      rw [hfilter]
      exact (Finset.card_map e.toEmbedding).symm
    have hreference : periodicReferenceTranslate g reference (eCube x) = reference x := by
      change reference ((x + g) - g) = reference x
      simp
    have hparity :
        decide ((X.filter (fun γ => filling γ x = true)).card % 2 = 1) =
          decide ((Y.filter (fun γ => filling γ (eCube x) = true)).card % 2 = 1) :=
      congrArg (fun k : ℕ => decide (k % 2 = 1)) hcount
    change matchingSectorReconstructSpin reference X
        (eCube.symm (eCube x)) =
      matchingSectorReconstructSpin (periodicReferenceTranslate g reference) Y
        (eCube x)
    rw [eCube.symm_apply_apply]
    simp only [matchingSectorReconstructSpin]
    rw [hreference, hparity]
  have hpmf := finiteGasObservablePMF_eq_of_equiv
    (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M))
    (H := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) (e := e) (hallowed := hallowed)
    (hcompatible := hcompatible) (hactivity := hactivity) (π := π) (ρ := ρ)
    (L := (UFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (M := (VFin : Set (MatchingSectorContour n Θ₁ Θ₂ M)))
    (observeG := fun X => periodicWindowEquiv g A
      (fun x : A => matchingSectorReconstructSpin reference X x.1))
    (observeH := fun Y => fun y : A.map (periodicCubeTranslateEquiv g).toEmbedding =>
      matchingSectorReconstructSpin (periodicReferenceTranslate g reference) Y y.1)
    (hobserve := hobserve)
  unfold matchingSectorFixedReferenceLocalWindowPMF
  simp only [UFin, VFin, z, finiteGasObservablePMF, PMF.map_comp, Function.comp_def]
  exact hpmf


end TiltedIsing.Impl.Ising
end
