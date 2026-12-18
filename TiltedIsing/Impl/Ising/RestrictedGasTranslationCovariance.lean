-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasReserve
public import TiltedIsing.Impl.Interface.TranslateBoundary
import Mathlib

/-! # Translation covariance of the unrestricted matching-sector potential

The infinite-height Ursell potential is invariant under every cylinder translation,
including vertical translations that are not quotient periods
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). This module is upstream of the restricted-gas
node so its source statement can expose the full covariance clause.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft
open scoped symmDiff

private def quotientPlaquetteTranslate {L : AddSubgroup Cube} (v : Cube)
    (p : MatchingCylinder.Plaquette L) : MatchingCylinder.Plaquette L :=
  (p.1 + QuotientAddGroup.mk v, p.2)

private theorem quotientPlaquetteTranslate_mk {L : AddSubgroup Cube}
    (v c : Cube) (i : Fin 3) :
    quotientPlaquetteTranslate (L := L) v
        ((QuotientAddGroup.mk c : MatchingCylinder.CubeClass L), i) =
      ((QuotientAddGroup.mk (c + v) : MatchingCylinder.CubeClass L), i) := by
  simp [quotientPlaquetteTranslate, ← QuotientAddGroup.mk_add]

private theorem project_translateBond {L : AddSubgroup Cube}
    (v : Cube) (b : Bond) :
    MatchingCylinder.project L (translateBond v b) =
      quotientPlaquetteTranslate v (MatchingCylinder.project L b) := by
  rcases b with ⟨c, i⟩
  rfl

private theorem isingPlaquetteAdj_translate (v : Cube) {b b' : Bond}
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

private theorem matchingCylinderAdjacent_translate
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

private theorem contourSectorHeight_add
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

private theorem quotientPlaquetteTranslate_cancel {L : AddSubgroup Cube}
    (v : Cube) (p : MatchingCylinder.Plaquette L) :
    quotientPlaquetteTranslate v (quotientPlaquetteTranslate (-v) p) = p := by
  rcases p with ⟨x, i⟩
  simp [quotientPlaquetteTranslate, sub_eq_add_neg, add_assoc]

private theorem quotientPlaquetteTranslate_cancel_left {L : AddSubgroup Cube}
    (v : Cube) (p : MatchingCylinder.Plaquette L) :
    quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v p) = p := by
  rcases p with ⟨x, i⟩
  simp [quotientPlaquetteTranslate, sub_eq_add_neg, add_assoc]

private theorem matchingCylinderGraphAdj_translate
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

private theorem project_translateBond_inverse {L : AddSubgroup Cube}
    (v : Cube) (b : Bond) :
    quotientPlaquetteTranslate v
      (MatchingCylinder.project L (translateBond (-v) b)) =
        MatchingCylinder.project L b := by
  rw [project_translateBond]
  exact quotientPlaquetteTranslate_cancel v (MatchingCylinder.project L b)

private theorem project_translateBond_support_mem_iff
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

private noncomputable def matchingSectorContourTranslate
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

private theorem matchingSectorContourTranslate_cancel
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourTranslate M (-v)
      (matchingSectorContourTranslate M v γ) = γ := by
  apply Subtype.ext
  ext p
  simp [matchingSectorContourTranslate, Finset.mem_map,
    matchingSectorPlaquetteTranslation, quotientPlaquetteTranslate,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private theorem matchingSectorContourTranslate_cancel_rev
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourTranslate M v
      (matchingSectorContourTranslate M (-v) γ) = γ := by
  apply Subtype.ext
  ext p
  simp [matchingSectorContourTranslate, Finset.mem_map,
    matchingSectorPlaquetteTranslation, quotientPlaquetteTranslate,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private theorem matchingSectorContourTranslate_mass
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinder.mass (matchingSectorContourTranslate M v γ) =
      MatchingCylinder.mass γ := by
  simp [MatchingCylinder.mass, matchingSectorContourTranslate]

private def matchingSectorUrsellTupleTranslate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    MatchingSectorUrsellTuple n Θ₁ Θ₂ M :=
  ⟨K.1, fun i => matchingSectorContourTranslate M v (K.2 i)⟩

private def matchingSectorUrsellTupleTranslateEquiv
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
    exact matchingSectorContourTranslate_cancel M v (xs i)
  right_inv K := by
    rcases K with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → MatchingSectorContour n Θ₁ Θ₂ M =>
      (⟨k, ys⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M))
    funext i
    exact matchingSectorContourTranslate_cancel_rev M v (xs i)

private theorem matchingSectorContourIncompatible_translate_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ δ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinder.Incompatible (matchingSectorContourTranslate M v γ)
        (matchingSectorContourTranslate M v δ) ↔
      MatchingCylinder.Incompatible γ δ := by
  change (∃ p ∈ (matchingSectorContourTranslate M v γ).1,
      ∃ q ∈ (matchingSectorContourTranslate M v δ).1,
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

private theorem ursellCoefficient_congr_map {P Q : Type*} {k : ℕ}
    (relP : P → P → Prop) (relQ : Q → Q → Prop)
    (f : P → Q) (xs : Fin (k + 1) → P)
    (hrel : ∀ i j, relP (xs i) (xs j) ↔ relQ (f (xs i)) (f (xs j))) :
    ursellCoefficient relP xs = ursellCoefficient relQ (fun i => f (xs i)) := by
  classical
  unfold ursellCoefficient
  apply Finset.sum_congr rfl
  intro E hE
  congr 1
  unfold graphWeight
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hij : i < j
  · simp only [dif_pos hij]
    by_cases hEij : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E
    · simp [hEij, hrel i j]
    · simp [hEij]
  · simp [hij]

private theorem matchingSectorUrsellTupleTerm_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (β : ℝ) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleTerm β (matchingSectorUrsellTupleTranslate M v K) =
      matchingSectorUrsellTupleTerm β K := by
  classical
  let f := matchingSectorContourTranslate M v
  have hrel (i j : Fin (K.1 + 1)) :
      MatchingCylinder.Incompatible (K.2 i) (K.2 j) ↔
        MatchingCylinder.Incompatible (f (K.2 i)) (f (K.2 j)) := by
    exact (matchingSectorContourIncompatible_translate_iff M v (K.2 i) (K.2 j)).symm
  have hcoef : matchingSectorUrsellCoefficient
      (matchingSectorUrsellTupleTranslate M v K) = matchingSectorUrsellCoefficient K := by
    change ursellCoefficient MatchingCylinder.Incompatible
      (fun i => f (K.2 i)) = ursellCoefficient MatchingCylinder.Incompatible K.2
    exact (ursellCoefficient_congr_map MatchingCylinder.Incompatible
      MatchingCylinder.Incompatible f K.2 hrel).symm
  have hcoef' : matchingSectorUrsellCoefficient
      (⟨K.1, fun i => f (K.2 i)⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) =
        matchingSectorUrsellCoefficient K := by
    simpa only [matchingSectorUrsellTupleTranslate] using hcoef
  have hprod : (∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (f (K.2 i))) =
      ∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (K.2 i) := by
    apply Finset.prod_congr rfl
    intro i hi
    change Real.exp (-β * (mass (f (K.2 i)) : ℝ)) =
      MatchingCylinder.activity β (K.2 i)
    calc
      Real.exp (-β * (mass (f (K.2 i)) : ℝ)) =
          Real.exp (-β * (mass (K.2 i) : ℝ)) := by
            rw [matchingSectorContourTranslate_mass]
      _ = MatchingCylinder.activity β (K.2 i) := rfl
  simp only [matchingSectorUrsellTupleTerm, matchingSectorUrsellTupleTranslate]
  change ((matchingSectorUrsellCoefficient
      (⟨K.1, fun i => f (K.2 i)⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)).re *
      (∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (f (K.2 i))) /
        (Nat.factorial (K.1 + 1) : ℝ)) = _
  rw [hcoef', hprod]

private theorem matchingSectorUrsellTupleSupport_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleSupport (matchingSectorUrsellTupleTranslate M v K) =
      (matchingSectorUrsellTupleSupport K).map
        (matchingSectorPlaquetteTranslation M v).toEmbedding := by
  classical
  ext p
  simp [matchingSectorUrsellTupleSupport, matchingSectorUrsellTupleTranslate,
    matchingSectorContourTranslate, Finset.mem_biUnion, Finset.mem_map,
    Finset.mem_univ]
  constructor
  · rintro ⟨i, hi, hmem⟩
    exact ⟨i, hmem⟩
  · rintro ⟨i, hmem⟩
    exact ⟨i, Finset.mem_univ i, hmem⟩

private theorem matchingSectorUrsellTupleTouches_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleTranslate M v K)
        (matchingSectorPlaquetteTranslation M v p) =
      matchingSectorUrsellTupleTouches K p := by
  apply Bool.eq_iff_iff.mpr
  rw [matchingSectorUrsellTupleTouches_iff,
    matchingSectorUrsellTupleTouches_iff,
    matchingSectorUrsellTupleSupport_translate]
  constructor
  · rintro ⟨q, hq, hrel⟩
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, hmap⟩
    rcases hrel with hEq | hadj
    · have hqeq : q₀ = p := (matchingSectorPlaquetteTranslation M v).injective
        (hmap.trans hEq)
      subst q₀
      exact ⟨p, hq₀, Or.inl rfl⟩
    · rw [← hmap] at hadj
      exact ⟨q₀, hq₀, Or.inr
        ((matchingCylinderGraphAdj_translate
          (L := contourSectorLattice n Θ₁ Θ₂ M) v).mp hadj)⟩
  · rintro ⟨q, hq, hrel⟩
    rcases hrel with hEq | hadj
    · subst q
      exact ⟨matchingSectorPlaquetteTranslation M v p,
        Finset.mem_map.mpr ⟨p, hq, rfl⟩, Or.inl rfl⟩
    · exact ⟨matchingSectorPlaquetteTranslation M v q,
        Finset.mem_map.mpr ⟨q, hq, rfl⟩, Or.inr
          ((matchingCylinderGraphAdj_translate
            (L := contourSectorLattice n Θ₁ Θ₂ M) v).mpr hadj)⟩

/-- The unrestricted rooted cluster potential is invariant under every cube translation, including
vertical shifts that are not periods of the quotient cylinder (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem matchingSectorUrsellPotential_translationCovariant_allTranslations
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (β : ℝ)
    [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))]
    (S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) (v : Cube) :
    clusterPotential (matchingSectorUrsellTupleTerm β)
      matchingSectorUrsellTupleTouches
        (S.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
      clusterPotential (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches S := by
  exact clusterPotential_translationCovariant
    (term := matchingSectorUrsellTupleTerm β)
    (touches := matchingSectorUrsellTupleTouches) (S := S)
    (shiftCluster := matchingSectorUrsellTupleTranslateEquiv M v)
    (shiftSite := matchingSectorPlaquetteTranslation M v)
    (hTerm := matchingSectorUrsellTupleTerm_translate M β v)
    (hTouches := matchingSectorUrsellTupleTouches_translate M v)

end TiltedIsing.Impl.Ising

end
