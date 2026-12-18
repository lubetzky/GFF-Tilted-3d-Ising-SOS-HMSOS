-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalFamily
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalSupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Reindexing third-stage transverse supports -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical

/-- Two ranges have the canonical reindexing when the maps have the same fibers. -/
theorem exists_rangeEquiv {α β γ : Type*} (f : α → β) (g : α → γ)
    (hfg : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : Set.range f ≃ Set.range g, ∀ x, e ⟨f x, x, rfl⟩ = ⟨g x, x, rfl⟩ := by
  classical
  let F (x : Set.range f) : Set.range g := ⟨g x.property.choose, _, rfl⟩
  have hF (x : α) : F ⟨f x, x, rfl⟩ = ⟨g x, x, rfl⟩ := by
    apply Subtype.ext
    exact (hfg _ _).mp (show f (⟨f x, x, rfl⟩ : Set.range f).property.choose = f x from
      (⟨f x, x, rfl⟩ : Set.range f).property.choose_spec)
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
      rw [hF, hF] at h
      exact Subtype.ext ((hfg x y).mpr (congrArg Subtype.val h))
    · rintro ⟨_, x, rfl⟩
      exact ⟨⟨f x, x, rfl⟩, hF x⟩
  exact ⟨Equiv.ofBijective F hbij, hF⟩

private theorem anchored_cube_sub_diag {W : Set HexVertex} {c : Cube} (a : ℤ)
    (hc : IsWCube W c) : IsWCube W (c - (a, a, a)) := by
  intro k
  rw [sub_eq_add_neg, hexTri_vertical]
  · exact hc k
  · simp [diagProj]

private theorem quotientColumn_add_period {L : Type} [AddCommGroup L]
    (G : L →+ Cube) (c : Cube) (d : L) :
    (QuotientAddGroup.mk (squareOfCube (c + G d)) : CylAxisSquareTorus G 2) =
      QuotientAddGroup.mk (squareOfCube c) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨d, ?_⟩
  change squareOfCube (G d) = squareOfCube c + squareOfCube (G d) - squareOfCube c
  abel

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- A copy of an actual third-stage block has a bijection of its changed
quotient columns, preserving star adjacency and induced by the common
lift. Both sides use the full, possibly winding disagreement support
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_supportEquiv
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let G := matchingPeriodHom (S₀).planeMatching
    let G' := matchingPeriodHom N'
    let q (c : Cube) : CylAxisSquareTorus G 2 := QuotientAddGroup.mk (squareOfCube c)
    let q' (c : Cube) : CylAxisSquareTorus G' 2 := QuotientAddGroup.mk (squareOfCube c)
    ∃ S' I' : Cube → Bool,
      CylSurface G' S' ∧ CylInterface G' I' ∧ AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∃ (F : Finset (CylAxisDefect G' 2 S')) (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty) ∧ combineCylAxisDefectFamily G' 2 S' F hsep = I') ∧
      ∃ e : ↥(q '' {c | I c ≠ S c}) ≃ ↥(q' '' {c | I' c ≠ S' c}),
        (∀ x y : ↥(q '' {c | I c ≠ S c}), CylAxisQuotientSqStarAdj G 2 x y ↔
          CylAxisQuotientSqStarAdj G' 2 (e x) (e y)) ∧
        ∀ c (_hc : IsWCube W c) (hm : I (c - (a, a, a)) ≠ S (c - (a, a, a))),
          let x : ↥(q '' {c | I c ≠ S c}) := ⟨q (c - (a, a, a)), _, hm, rfl⟩
          (e x).val = q' (c - (b, b, b)) := by
  intro N' a b W S I G G' q q'
  obtain ⟨S', I', hS', hI', hanti, hsort, hcopy, hchanges, hF⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_defectFamily U s B P hP root hM hW
      N hL hN h₃M h₃N height
  refine ⟨S', I', hS', hI', hanti, hsort, hcopy, hF, ?_⟩
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let Z := {c : Cube // IsWCube W c ∧ I (c - A) ≠ S (c - A)}
  let f (c : Z) := q (c.val - A)
  let g (c : Z) := q' (c.val - D)
  have hrel (x y : Z) :
      (f x = f y ↔ g x = g y) ∧
      (CylAxisQuotientSqStarAdj G 2 (f x) (f y) ↔
        CylAxisQuotientSqStarAdj G' 2 (g x) (g y)) := by
    have h := auxiliaryNormalizedBlock_thirdSupport_quotientRelations U s B P hP root hM hW
      N' hN (anchored_cube_sub_diag a x.property.1) (anchored_cube_sub_diag a y.property.1)
      x.property.2 y.property.2 0 (D - A)
    have shift (c : Cube) : c - A - (D - A) = c - D := by abel
    dsimp only at h
    rw [sub_zero, sub_zero,
      show x.val - (a, a, a) - (D - A) = x.val - D from shift x.val,
      show y.val - (a, a, a) - (D - A) = y.val - D from shift y.val] at h
    exact h
  have hf : Set.range f = q '' {c | I c ≠ S c} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val - A, x.property.2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      change I c ≠ S c at hc
      have hperiod (d : Λ) : I (c + G d) ≠ S (c + G d) := by
        change B.val.history.interface (c + G d) ≠ B.val.history.lower.finalSurface (c + G d)
        rw [B.val.history.interfaceAdmissible.1, B.val.history.lower.finalPeriodic.1]
        exact hc
      have lift : ∃ d : Λ, IsWCube W (c + G d + A) := by
        by_cases he : I c = auxiliaryReference S₀ c
        · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
            S (Or.inr (Or.inl rfl)) c (fun he' => hc (he.trans he'.symm)) a
        · exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW
            I (Or.inr (Or.inr rfl)) c he a
      obtain ⟨d, hd⟩ := lift
      have hcd : c + G d + A - A = c + G d := add_sub_cancel_right _ _
      refine ⟨⟨c + G d + A, hd, ?_⟩, ?_⟩
      · rw [hcd]; exact hperiod d
      · change q (c + G d + A - A) = q c
        rw [hcd]
        exact quotientColumn_add_period G c d
  have hg : Set.range g = q' '' {c | I' c ≠ S' c} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val - D, (hchanges x.val).mpr ⟨0, by simpa only [map_zero, sub_zero] using x.property⟩,
        rfl⟩
    · rintro ⟨c, hc, rfl⟩
      change I' c ≠ S' c at hc
      have hc' : I' (c + D - D) ≠ S' (c + D - D) := by simpa only [add_sub_cancel_right] using hc
      obtain ⟨d, hd, hdiff⟩ := (hchanges (c + D)).mp hc'
      refine ⟨⟨c + D - G' d, hd, hdiff⟩, ?_⟩
      change q' (c + D - G' d - D) = q' c
      rw [show c + D - G' d - D = c + G' (-d) by rw [map_neg]; abel]
      exact quotientColumn_add_period G' c (-d)
  obtain ⟨e, he⟩ := exists_rangeEquiv f g (fun x y => (hrel x y).1)
  have ha (x y : Set.range f) :
      CylAxisQuotientSqStarAdj G 2 x y ↔ CylAxisQuotientSqStarAdj G' 2 (e x) (e y) := by
    obtain ⟨x, u, rfl⟩ := x
    obtain ⟨y, v, rfl⟩ := y
    rw [he, he]
    exact (hrel u v).2
  let ef : ↥(q '' {c | I c ≠ S c}) ≃ Set.range f :=
    Equiv.subtypeEquivRight (fun x => by rw [hf])
  let eg : Set.range g ≃ ↥(q' '' {c | I' c ≠ S' c}) :=
    Equiv.subtypeEquivRight (fun x => by rw [hg])
  refine ⟨ef.trans (e.trans eg), fun x y => ha (ef x) (ef y), ?_⟩
  intro c hc hm
  exact congrArg Subtype.val (he ⟨c, hc, hm⟩)

end TiltedIsing.Impl.RG
