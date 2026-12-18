-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
public import TiltedIsing.Impl.Ising.MatchingCylinderAncestorBudget

import Mathlib.Tactic

/-!
# Copying zero-end contours between two period quotients

The lifting step of `prop:ising-admissible-perturbation` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]) copies a contour cluster from one cylinder `ℤ³/L₁` to another `ℤ³/L₂` through the
part of `ℤ³` lying above a fixed component `W` of a lifted pattern: "Copy a carrier projecting into `P̃` with its relative heights and those period identifications. … Thus the filling can be copied on the same component and extended by zero outside it. … Uniqueness gives the transported zero-end filling."

This module isolates the argument. A `ContourTransferRegion` records the only properties of the
component that the argument uses: `W` lies in a larger set `Lift` invariant under both lattices,
it is closed in `Lift` under honeycomb adjacency, and a lattice vector which moves a triangle of
`W` into `W` lies in `L₁` exactly when it lies in `L₂` and preserves `W` (the stabilizer `H_P` and
its common period map, `periodMapStabilizer`). Faces and cubes whose projection lies in `W` are
called `W`-faces and `W`-cubes.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

noncomputable section

/-- The geometric data of a lifted-pattern component used to copy contours from `ℤ³/L₁` to
`ℤ³/L₂` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
structure ContourTransferRegion (L₁ L₂ : AddSubgroup Cube) where
  W : Set HexVertex
  Lift : Set HexVertex
  W_sub : W ⊆ Lift
  periodic : ∀ x : Cube, (x ∈ L₁ ∨ x ∈ L₂) → ∀ v ∈ Lift, translateHex (diagProj x) v ∈ Lift
  component : ∀ v w, v ∈ W → w ∈ Lift → honeycomb.Adj v w → w ∈ W
  ident : ∀ x : Cube, (x ∈ L₁ ∨ x ∈ L₂) →
    (∃ v ∈ W, translateHex (diagProj x) v ∈ W) → (x ∈ L₁ ↔ x ∈ L₂)
  stab : ∀ x : Cube, (x ∈ L₁ ∨ x ∈ L₂) →
    (∃ v ∈ W, translateHex (diagProj x) v ∈ W) → ∀ w, translateHex (diagProj x) w ∈ W ↔ w ∈ W

variable {L₁ L₂ : AddSubgroup Cube}

/-- The same region, read from `L₂` to `L₁`. -/
def ContourTransferRegion.symm (R : ContourTransferRegion L₁ L₂) :
    ContourTransferRegion L₂ L₁ where
  W := R.W
  Lift := R.Lift
  W_sub := R.W_sub
  periodic := fun x hx => R.periodic x hx.symm
  component := R.component
  ident := fun x hx hv => (R.ident x hx.symm hv).symm
  stab := fun x hx hv => R.stab x hx.symm hv

/-- A unit face whose projection lies in `W`. -/
def IsWBond (W : Set HexVertex) (b : Bond) : Prop :=
  ∀ v ∈ projectedPlaquetteTriangles b, v ∈ W

/-- A unit cube whose projected hexagon lies in `W`. -/
def IsWCube (W : Set HexVertex) (c : Cube) : Prop := ∀ k, hexTri c k ∈ W

/-- A unit cube whose projected hexagon meets `W`. -/
def MeetsW (W : Set HexVertex) (c : Cube) : Prop := ∃ k, hexTri c k ∈ W

theorem projectedPlaquetteTriangles_nonempty (b : Bond) :
    ∃ v, v ∈ projectedPlaquetteTriangles b :=
  ⟨(plaquetteEdge b.1 b.2).1, (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)⟩

theorem IsWBond.vertical {W : Set HexVertex} {b : Bond} (hb : IsWBond W b) {t : Cube}
    (ht : diagProj t = 0) : IsWBond W (interfaceTranslateBond t b) := by
  intro v hv
  rw [projectedPlaquetteTriangles_vertical t ht] at hv
  exact hb v hv

theorem interfaceTranslateBond_add (x y : Cube) (b : Bond) :
    interfaceTranslateBond x (interfaceTranslateBond y b) = interfaceTranslateBond (y + x) b := by
  simp [interfaceTranslateBond, add_assoc]

theorem interfaceTranslateBond_zero (b : Bond) : interfaceTranslateBond 0 b = b := by
  simp [interfaceTranslateBond]

theorem interfaceTranslateBond_neg_cancel (t : Cube) (b : Bond) :
    interfaceTranslateBond (-t) (interfaceTranslateBond t b) = b := by
  rw [interfaceTranslateBond_add]
  simp [interfaceTranslateBond]

/-- Two faces have the same quotient plaquette exactly when they differ by a period. -/
theorem project_eq_iff_translate {L : AddSubgroup Cube} {b b' : Bond} :
    project L b' = project L b ↔ ∃ x ∈ L, b' = interfaceTranslateBond x b := by
  constructor
  · intro h
    have h1 : (QuotientAddGroup.mk b'.1 : CubeClass L) = QuotientAddGroup.mk b.1 := by
      have := congrArg Prod.fst h
      simpa [project] using this
    have h2 : b'.2 = b.2 := by
      have := congrArg Prod.snd h
      simpa [project] using this
    rw [QuotientAddGroup.eq] at h1
    refine ⟨b'.1 - b.1, ?_, ?_⟩
    · have := L.neg_mem h1
      simpa [sub_eq_add_neg, add_comm] using this
    · apply Prod.ext
      · simp [interfaceTranslateBond]
      · exact h2
  · rintro ⟨x, hx, rfl⟩
    apply Prod.ext
    · change (QuotientAddGroup.mk (b.1 + x) : CubeClass L) = QuotientAddGroup.mk b.1
      rw [QuotientAddGroup.eq]
      simpa using L.neg_mem hx
    · rfl

theorem project_interfaceTranslateBond_of_mem {L : AddSubgroup Cube} {x : Cube} (hx : x ∈ L)
    (b : Bond) : project L (interfaceTranslateBond x b) = project L b :=
  project_eq_iff_translate.mpr ⟨x, hx, rfl⟩

theorem cubeClass_eq_iff_translate {L : AddSubgroup Cube} {c c' : Cube} :
    (QuotientAddGroup.mk c' : CubeClass L) = QuotientAddGroup.mk c ↔ ∃ x ∈ L, c' = c + x := by
  rw [QuotientAddGroup.eq]
  constructor
  · intro h
    refine ⟨c' - c, ?_, by abel⟩
    have := L.neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this
  · rintro ⟨x, hx, rfl⟩
    simpa using L.neg_mem hx

namespace ContourTransferRegion

variable (R : ContourTransferRegion L₁ L₂)

/-- A period translate of a `W`-face whose projection meets `W` is again a `W`-face, and its
period lies in both lattices or in neither. -/
theorem translate_wbond {a : Bond} (ha : IsWBond R.W a) {x : Cube} (hx : x ∈ L₁ ∨ x ∈ L₂)
    (hmeet : ∃ v ∈ projectedPlaquetteTriangles (interfaceTranslateBond x a), v ∈ R.W) :
    IsWBond R.W (interfaceTranslateBond x a) ∧ (x ∈ L₁ ↔ x ∈ L₂) := by
  obtain ⟨v, hv, hvW⟩ := hmeet
  rw [mem_projectedPlaquetteTriangles_translate] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hex : ∃ v ∈ R.W, translateHex (diagProj x) v ∈ R.W := ⟨u, ha u hu, hvW⟩
  refine ⟨?_, R.ident x hx hex⟩
  intro w hw
  rw [mem_projectedPlaquetteTriangles_translate] at hw
  obtain ⟨u', hu', rfl⟩ := hw
  exact (R.stab x hx hex u').mpr (ha u' hu')

/-- The cube version of `translate_wbond`. -/
theorem translate_wcube {c : Cube} (hc : IsWCube R.W c) {x : Cube} (hx : x ∈ L₁ ∨ x ∈ L₂)
    (hmeet : MeetsW R.W (c + x)) : IsWCube R.W (c + x) ∧ (x ∈ L₁ ↔ x ∈ L₂) := by
  obtain ⟨k, hk⟩ := hmeet
  rw [hexTri_translate] at hk
  have hex : ∃ v ∈ R.W, translateHex (diagProj x) v ∈ R.W := ⟨hexTri c k, hc k, hk⟩
  refine ⟨?_, R.ident x hx hex⟩
  intro k'
  rw [hexTri_translate]
  exact (R.stab x hx hex _).mpr (hc k')

/-- A face edge-adjacent to a `W`-face, which is a period translate of a `W`-face, meets `W`
(the touching lemma). -/
theorem adj_meets {a b a' : Bond} (ha : IsWBond R.W a)
    (hadj : TiltedIsing.PlaquetteAdj a b ∨ TiltedIsing.PlaquetteAdj b a)
    (ha' : IsWBond R.W a') {x : Cube} (hx : x ∈ L₁ ∨ x ∈ L₂)
    (hb : b = interfaceTranslateBond x a') :
    ∃ v ∈ projectedPlaquetteTriangles b, v ∈ R.W := by
  have hLift : ∀ u' ∈ projectedPlaquetteTriangles b, u' ∈ R.Lift := by
    intro u' hu'
    rw [hb, mem_projectedPlaquetteTriangles_translate] at hu'
    obtain ⟨u'', hu'', rfl⟩ := hu'
    exact R.periodic x hx _ (R.W_sub (ha' u'' hu''))
  rcases hadj with hadj | hadj
  · obtain ⟨u, hu, u', hu', hrel⟩ := plaquetteAdj_projection_touch hadj
    refine ⟨u', hu', ?_⟩
    rcases hrel with heq | hrel
    · rw [← heq]
      exact ha u hu
    · exact R.component u u' (ha u hu) (hLift u' hu') hrel
  · obtain ⟨u', hu', u, hu, hrel⟩ := plaquetteAdj_projection_touch hadj
    refine ⟨u', hu', ?_⟩
    rcases hrel with heq | hrel
    · rw [heq]
      exact ha u hu
    · exact R.component u u' (ha u hu) (hLift u' hu') hrel.symm

end ContourTransferRegion

/-! ### The transfer map on plaquettes -/

/-- A chosen face over `q` whose projection lies in `W`, when one exists. -/
def wLiftBond (W : Set HexVertex) {L : AddSubgroup Cube} (q : Plaquette L) : Bond := by
  classical
  exact if h : ∃ b, project L b = q ∧ IsWBond W b then h.choose else lift q

/-- The quotient plaquette has a face over it projecting into `W`. -/
def HasWLift (W : Set HexVertex) {L : AddSubgroup Cube} (q : Plaquette L) : Prop :=
  ∃ b, project L b = q ∧ IsWBond W b

theorem wLiftBond_spec {W : Set HexVertex} {L : AddSubgroup Cube} {q : Plaquette L}
    (h : HasWLift W q) : project L (wLiftBond W q) = q ∧ IsWBond W (wLiftBond W q) := by
  classical
  have h' : ∃ b, project L b = q ∧ IsWBond W b := h
  unfold wLiftBond
  rw [dif_pos h']
  exact h'.choose_spec

/-- Copy a quotient plaquette of `ℤ³/L₁` to `ℤ³/L₂` through its `W`-face, shifted by `t`. -/
def transferPlaquette (W : Set HexVertex) (L₁ L₂ : AddSubgroup Cube) (t : Cube)
    (q : Plaquette L₁) : Plaquette L₂ :=
  project L₂ (interfaceTranslateBond t (wLiftBond W q))

namespace ContourTransferRegion

variable (R : ContourTransferRegion L₁ L₂)

/-- The copy does not depend on the choice of the `W`-face. -/
theorem transferPlaquette_eq {b : Bond} (hb : IsWBond R.W b) (t : Cube) :
    transferPlaquette R.W L₁ L₂ t (project L₁ b) = project L₂ (interfaceTranslateBond t b) := by
  have hlift : HasWLift R.W (project L₁ b) := ⟨b, rfl, hb⟩
  obtain ⟨hw, hwW⟩ := wLiftBond_spec hlift
  unfold transferPlaquette
  generalize wLiftBond R.W (project L₁ b) = w at hw hwW ⊢
  obtain ⟨x, hx, hbx⟩ := project_eq_iff_translate.mp hw.symm
  have hmeet : ∃ v ∈ projectedPlaquetteTriangles (interfaceTranslateBond x w), v ∈ R.W := by
    rw [← hbx]
    obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty b
    exact ⟨v, hv, hb v hv⟩
  have hx₂ : x ∈ L₂ := (R.translate_wbond hwW (Or.inl hx) hmeet).2.mp hx
  symm
  apply project_eq_iff_translate.mpr
  refine ⟨x, hx₂, ?_⟩
  rw [hbx, interfaceTranslateBond_add, interfaceTranslateBond_add, add_comm]

/-- The copy is injective on plaquettes with `W`-faces. -/
theorem transferPlaquette_injective {b b' : Bond} (hb : IsWBond R.W b) (hb' : IsWBond R.W b')
    (t : Cube)
    (h : transferPlaquette R.W L₁ L₂ t (project L₁ b) =
      transferPlaquette R.W L₁ L₂ t (project L₁ b')) :
    project L₁ b = project L₁ b' := by
  rw [R.transferPlaquette_eq hb, R.transferPlaquette_eq hb'] at h
  obtain ⟨x, hx, hbx⟩ := project_eq_iff_translate.mp h
  have hbx' : b = interfaceTranslateBond x b' := by
    have h1 := congrArg Prod.fst hbx
    have h2 := congrArg Prod.snd hbx
    simp only [interfaceTranslateBond] at h1 h2
    apply Prod.ext
    · show b.1 = b'.1 + x
      calc b.1 = (b.1 + t) - t := by abel
        _ = (b'.1 + t + x) - t := by rw [h1]
        _ = b'.1 + x := by abel
    · exact h2
  have hmeet : ∃ v ∈ projectedPlaquetteTriangles (interfaceTranslateBond x b'), v ∈ R.W := by
    rw [← hbx']
    obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty b
    exact ⟨v, hv, hb v hv⟩
  have hx₁ : x ∈ L₁ := (R.translate_wbond hb' (Or.inr hx) hmeet).2.mpr hx
  rw [hbx']
  exact project_interfaceTranslateBond_of_mem hx₁ b'

/-- Lift an edge of the quotient plaquette graph from a prescribed face over its first end. -/
theorem graph_adj_lift {L : AddSubgroup Cube} {p q : Plaquette L} (h : (graph L).Adj p q)
    (a : Bond) (ha : project L a = p) :
    ∃ b, project L b = q ∧ (TiltedIsing.PlaquetteAdj a b ∨ TiltedIsing.PlaquetteAdj b a) := by
  rcases h with ⟨_, hrel | hrel⟩
  · obtain ⟨b₁, b₂, hb₁, hb₂, hadj⟩ := hrel
    obtain ⟨y, hy, hay⟩ := project_eq_iff_translate.mp (ha.trans hb₁.symm)
    refine ⟨interfaceTranslateBond y b₂, ?_, Or.inl ?_⟩
    · rw [project_interfaceTranslateBond_of_mem hy, hb₂]
    · rw [hay]
      exact plaquetteAdj_interfaceTranslate y hadj
  · obtain ⟨b₂, b₁, hb₂, hb₁, hadj⟩ := hrel
    obtain ⟨y, hy, hay⟩ := project_eq_iff_translate.mp (ha.trans hb₁.symm)
    refine ⟨interfaceTranslateBond y b₂, ?_, Or.inr ?_⟩
    · rw [project_interfaceTranslateBond_of_mem hy, hb₂]
    · rw [hay]
      exact plaquetteAdj_interfaceTranslate y hadj

theorem graph_adj_of_plaquetteAdj {L : AddSubgroup Cube} {a b : Bond}
    (hadj : TiltedIsing.PlaquetteAdj a b ∨ TiltedIsing.PlaquetteAdj b a)
    (hne : project L a ≠ project L b) : (graph L).Adj (project L a) (project L b) := by
  refine ⟨hne, ?_⟩
  rcases hadj with hadj | hadj
  · exact Or.inl ⟨a, b, rfl, rfl, hadj⟩
  · exact Or.inr ⟨b, a, rfl, rfl, hadj⟩

/-- An edge of the quotient graph between two plaquettes with `W`-faces lifts to an edge between
`W`-faces. -/
theorem graph_adj_wlift {p q : Plaquette L₁} (hp : HasWLift R.W p) (hq : HasWLift R.W q)
    (h : (graph L₁).Adj p q) {a : Bond} (ha : project L₁ a = p) (haW : IsWBond R.W a) :
    ∃ b, project L₁ b = q ∧ IsWBond R.W b ∧
      (TiltedIsing.PlaquetteAdj a b ∨ TiltedIsing.PlaquetteAdj b a) := by
  obtain ⟨b, hb, hadj⟩ := graph_adj_lift h a ha
  obtain ⟨hwq, hwqW⟩ := wLiftBond_spec hq
  obtain ⟨z, hz, hbz⟩ := project_eq_iff_translate.mp (hb.trans hwq.symm)
  have hmeet := R.adj_meets haW hadj hwqW (Or.inl hz) hbz
  rw [hbz] at hmeet
  refine ⟨b, hb, ?_, hadj⟩
  rw [hbz]
  exact (R.translate_wbond hwqW (Or.inl hz) hmeet).1

/-- The copy preserves adjacency of plaquettes with `W`-faces. -/
theorem transferPlaquette_adj {p q : Plaquette L₁} (hp : HasWLift R.W p) (hq : HasWLift R.W q)
    (h : (graph L₁).Adj p q) (t : Cube) :
    (graph L₂).Adj (transferPlaquette R.W L₁ L₂ t p) (transferPlaquette R.W L₁ L₂ t q) := by
  obtain ⟨hwp, hwpW⟩ := wLiftBond_spec hp
  obtain ⟨b, hb, hbW, hadj⟩ := R.graph_adj_wlift hp hq h hwp hwpW
  rw [← hwp, ← hb, R.transferPlaquette_eq hwpW, R.transferPlaquette_eq hbW]
  apply graph_adj_of_plaquetteAdj
  · rcases hadj with hadj | hadj
    · exact Or.inl (plaquetteAdj_interfaceTranslate t hadj)
    · exact Or.inr (plaquetteAdj_interfaceTranslate t hadj)
  · intro heq
    rw [← R.transferPlaquette_eq hwpW, ← R.transferPlaquette_eq hbW] at heq
    have := R.transferPlaquette_injective hwpW hbW t heq
    rw [hwp, hb] at this
    exact h.ne this

/-- Copying back with the opposite shift returns the original plaquette. -/
theorem transferPlaquette_symm {q : Plaquette L₁} (hq : HasWLift R.W q) (t : Cube)
    (ht : diagProj t = 0) :
    transferPlaquette R.W L₂ L₁ (-t) (transferPlaquette R.W L₁ L₂ t q) = q := by
  obtain ⟨hw, hwW⟩ := wLiftBond_spec hq
  rw [← hw, R.transferPlaquette_eq hwW]
  have h := R.symm.transferPlaquette_eq (b := interfaceTranslateBond t (wLiftBond R.W q))
    (hwW.vertical ht) (-t)
  rw [interfaceTranslateBond_neg_cancel] at h
  exact h

theorem transferPlaquette_hasWLift {q : Plaquette L₁} (hq : HasWLift R.W q) (t : Cube)
    (ht : diagProj t = 0) : HasWLift R.W (transferPlaquette R.W L₁ L₂ t q) := by
  obtain ⟨hw, hwW⟩ := wLiftBond_spec hq
  exact ⟨interfaceTranslateBond t (wLiftBond R.W q), rfl, hwW.vertical ht⟩

/-- Closed edge-neighbourhoods are copied plaquette by plaquette, provided every plaquette of the
source neighbourhood has a `W`-face. -/
theorem closedNeighbors_transfer {q : Plaquette L₁}
    (hN : ∀ r ∈ closedNeighbors q, HasWLift R.W r) (t : Cube) (ht : diagProj t = 0)
    (r' : Plaquette L₂) :
    r' ∈ closedNeighbors (transferPlaquette R.W L₁ L₂ t q) ↔
      ∃ r ∈ closedNeighbors q, r' = transferPlaquette R.W L₁ L₂ t r := by
  have hq : HasWLift R.W q := hN q ((mem_closedNeighbors q q).mpr (Or.inl rfl))
  constructor
  · intro hr'
    rcases (mem_closedNeighbors _ _).mp hr' with heq | hadj
    · exact ⟨q, (mem_closedNeighbors q q).mpr (Or.inl rfl), heq.symm⟩
    · obtain ⟨hw, hwW⟩ := wLiftBond_spec hq
      have ha := (R.transferPlaquette_eq hwW t)
      rw [hw] at ha
      obtain ⟨b'', hb'', hadj''⟩ := graph_adj_lift hadj _ ha.symm
      let b₀ := interfaceTranslateBond (-t) b''
      have hb₀ : b'' = interfaceTranslateBond t b₀ := by
        simp only [b₀, interfaceTranslateBond_add, neg_add_cancel, interfaceTranslateBond_zero]
      have hadj₀ : TiltedIsing.PlaquetteAdj (wLiftBond R.W q) b₀ ∨
          TiltedIsing.PlaquetteAdj b₀ (wLiftBond R.W q) := by
        rcases hadj'' with h | h
        · left
          have := plaquetteAdj_interfaceTranslate (-t) h
          rwa [interfaceTranslateBond_neg_cancel] at this
        · right
          have := plaquetteAdj_interfaceTranslate (-t) h
          rwa [interfaceTranslateBond_neg_cancel] at this
      have hr : project L₁ b₀ ∈ closedNeighbors q := by
        rw [mem_closedNeighbors]
        by_cases hrq : q = project L₁ b₀
        · exact Or.inl hrq
        · right
          rw [← hw]
          exact graph_adj_of_plaquetteAdj hadj₀ (by rwa [hw])
      obtain ⟨hwr, hwrW⟩ := wLiftBond_spec (hN _ hr)
      obtain ⟨z, hz, hbz⟩ := project_eq_iff_translate.mp hwr.symm
      have hmeet := R.adj_meets hwW hadj₀ hwrW (Or.inl hz) hbz
      have hb₀W : IsWBond R.W b₀ := by
        rw [hbz] at hmeet ⊢
        exact (R.translate_wbond hwrW (Or.inl hz) hmeet).1
      refine ⟨project L₁ b₀, hr, ?_⟩
      rw [R.transferPlaquette_eq hb₀W, ← hb₀, hb'']
  · rintro ⟨r, hr, rfl⟩
    rw [mem_closedNeighbors]
    rcases (mem_closedNeighbors _ _).mp hr with heq | hadj
    · exact Or.inl (by rw [heq])
    · exact Or.inr (R.transferPlaquette_adj hq (hN r hr) hadj t)

end ContourTransferRegion

/-! ### Contours -/

/-- The copied support of a contour. -/
def transferSupport (W : Set HexVertex) (L₁ L₂ : AddSubgroup Cube) (t : Cube)
    (S : Finset (Plaquette L₁)) : Finset (Plaquette L₂) := by
  classical
  exact S.image (transferPlaquette W L₁ L₂ t)

theorem mem_transferSupport {W : Set HexVertex} {t : Cube} {S : Finset (Plaquette L₁)}
    {q' : Plaquette L₂} :
    q' ∈ transferSupport W L₁ L₂ t S ↔ ∃ q ∈ S, transferPlaquette W L₁ L₂ t q = q' := by
  classical
  unfold transferSupport
  exact Finset.mem_image

/-- The copied filling: a cube class of `ℤ³/L₂` is filled when it is the copy of a filled
`W`-cube. -/
def transferFilling (W : Set HexVertex) (L₁ L₂ : AddSubgroup Cube) (t : Cube)
    (τ : CubeClass L₁ → Bool) : CubeClass L₂ → Bool := by
  classical
  exact fun q => decide (∃ c : Cube, τ (QuotientAddGroup.mk c) = true ∧ IsWCube W c ∧
    (QuotientAddGroup.mk (c + t) : CubeClass L₂) = q)

namespace ContourTransferRegion

variable (R : ContourTransferRegion L₁ L₂)

section Filling

variable {h₁ : CubeClass L₁ → ℝ} (ℓ₁ : Cube →+ ℝ)
  (hh₁ : ∀ x : Cube, h₁ (QuotientAddGroup.mk x) = ℓ₁ x)
  (hdiag₁ : ℓ₁ ((1, 1, 1) : Cube) = 1)
  {S : Finset (Plaquette L₁)} {τ : CubeClass L₁ → Bool}
  (hτ : IsZeroEndFilling h₁ S τ) (hW : ∀ q ∈ S, HasWLift R.W q)

include hh₁ hdiag₁ hτ in
/-- A filled cube lies below and above disagreement faces: going up or down the diagonal far
enough reaches the zero ends. -/
theorem filled_exists_ends {c : Cube} (hc : τ (QuotientAddGroup.mk c) = true) :
    ∃ K : ℕ, τ (QuotientAddGroup.mk (c + (K : ℤ) • ((1, 1, 1) : Cube))) = false ∧
      τ (QuotientAddGroup.mk (c - (K : ℤ) • ((1, 1, 1) : Cube))) = false := by
  obtain ⟨H, hH⟩ := hτ.1
  obtain ⟨K, hK⟩ := exists_nat_gt (H + |ℓ₁ c|)
  have hval (s : ℤ) : h₁ (QuotientAddGroup.mk (c + s • ((1, 1, 1) : Cube))) = ℓ₁ c + s := by
    rw [hh₁, map_add, map_zsmul, hdiag₁, zsmul_eq_mul, mul_one]
  have hsub : c - (K : ℤ) • ((1, 1, 1) : Cube) = c + (-(K : ℤ)) • ((1, 1, 1) : Cube) := by
    rw [neg_smul, sub_eq_add_neg]
  refine ⟨K, hH _ ?_, hH _ ?_⟩
  · rw [hval]
    push_cast
    have h1 := le_abs_self (ℓ₁ c + (K : ℝ))
    have h2 := neg_abs_le (ℓ₁ c)
    linarith
  · rw [hsub, hval]
    push_cast
    have h1 := neg_le_abs (ℓ₁ c + -(K : ℝ))
    have h2 := le_abs_self (ℓ₁ c)
    linarith

include hh₁ hdiag₁ hτ hW in
/-- Every triangle of the hexagon of a filled cube lies in `Lift`: the diagonal line through it
crosses a disagreement face, which is a period translate of a `W`-face. -/
theorem filled_hexTri_mem_lift {c : Cube} (hc : τ (QuotientAddGroup.mk c) = true) (k : Fin 6) :
    hexTri c k ∈ R.Lift := by
  obtain ⟨K, hKup, -⟩ := filled_exists_ends ℓ₁ hh₁ hdiag₁ hτ hc
  obtain ⟨m, j, hdis, hmem⟩ := hexLine_up_disagreement (fun x => τ (QuotientAddGroup.mk x))
    c k K hc hKup
  have hS : project L₁ (hexLinePath c k m, j) ∈ S := (hτ.2 _).mp hdis
  obtain ⟨hw, hwW⟩ := wLiftBond_spec (hW _ hS)
  obtain ⟨x, hx, hbx⟩ := project_eq_iff_translate.mp hw.symm
  rw [hbx, mem_projectedPlaquetteTriangles_translate] at hmem
  obtain ⟨u, hu, hcu⟩ := hmem
  rw [hcu]
  exact R.periodic x (Or.inl hx) _ (R.W_sub (hwW u hu))

include hh₁ hdiag₁ hτ hW in
/-- A filled cube whose hexagon meets `W` is a `W`-cube. -/
theorem filled_isWCube {c : Cube} (hc : τ (QuotientAddGroup.mk c) = true)
    (hmeet : MeetsW R.W c) : IsWCube R.W c := by
  obtain ⟨k₀, hk₀⟩ := hmeet
  exact hexTri_all_mem_of_one R.component c
    (fun k => R.filled_hexTri_mem_lift ℓ₁ hh₁ hdiag₁ hτ hW hc k) hk₀

include hh₁ hdiag₁ hτ hW in
/-- On cubes whose hexagon meets `W`, the copied filling agrees with the original one. -/
theorem transferFilling_agree (t : Cube) {c : Cube} (hmeet : MeetsW R.W c) :
    transferFilling R.W L₁ L₂ t τ (QuotientAddGroup.mk (c + t)) = τ (QuotientAddGroup.mk c) := by
  classical
  unfold transferFilling
  by_cases hc : τ (QuotientAddGroup.mk c) = true
  · rw [hc]
    simp only [decide_eq_true_eq]
    exact ⟨c, hc, R.filled_isWCube ℓ₁ hh₁ hdiag₁ hτ hW hc hmeet, rfl⟩
  · have hc' : τ (QuotientAddGroup.mk c) = false := by simpa using hc
    rw [hc']
    simp only [decide_eq_false_iff_not, not_exists, not_and]
    intro c'' hc'' hc''W hmk
    obtain ⟨x, hx, hxc⟩ := cubeClass_eq_iff_translate.mp hmk.symm
    have hx' : c = c'' + x := by
      calc c = (c + t) - t := by abel
        _ = (c'' + t + x) - t := by rw [hxc]
        _ = c'' + x := by abel
    have hmeet' : MeetsW R.W (c'' + x) := hx' ▸ hmeet
    have hx₁ : x ∈ L₁ := (R.translate_wcube hc''W (Or.inr hx) hmeet').2.mpr hx
    have : (QuotientAddGroup.mk c : CubeClass L₁) = QuotientAddGroup.mk c'' :=
      cubeClass_eq_iff_translate.mpr ⟨x, hx₁, hx'⟩
    rw [this, hc''] at hc'
    exact Bool.noConfusion hc'

theorem meetsW_of_face {W : Set HexVertex} {b : Bond} (hb : IsWBond W b) :
    MeetsW W b.1 ∧ MeetsW W (b.1 + TiltedIsing.unitVec b.2) := by
  obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty b
  obtain ⟨k, hk⟩ := face_mem_hexTri b.1 b.2 v hv
  obtain ⟨k', hk'⟩ := face_mem_hexTri_succ b.1 b.2 v hv
  exact ⟨⟨k, hk ▸ hb v hv⟩, ⟨k', hk' ▸ hb v hv⟩⟩

theorem isWBond_of_isWCube {W : Set HexVertex} {c : Cube} (hc : IsWCube W c) (i : Fin 3) :
    IsWBond W (c, i) := by
  intro v hv
  obtain ⟨k, hk⟩ := face_mem_hexTri c i v hv
  rw [hk]
  exact hc k

theorem isWBond_of_isWCube_succ {W : Set HexVertex} {c : Cube} (i : Fin 3)
    (hc : IsWCube W (c + TiltedIsing.unitVec i)) : IsWBond W (c, i) := by
  intro v hv
  obtain ⟨k, hk⟩ := face_mem_hexTri_succ c i v hv
  rw [hk]
  exact hc k

include hh₁ hdiag₁ hτ hW in
/-- **The copied filling has exactly the copied contour as its disagreement set.** -/
theorem transferFilling_disagreement (t : Cube) (ht : diagProj t = 0) (b : Bond) :
    (transferFilling R.W L₁ L₂ t τ (QuotientAddGroup.mk b.1) ≠
        transferFilling R.W L₁ L₂ t τ
          (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) ↔
      project L₂ b ∈ transferSupport R.W L₁ L₂ t S := by
  classical
  have hagree : ∀ c : Cube, MeetsW R.W c →
      transferFilling R.W L₁ L₂ t τ (QuotientAddGroup.mk (c + t)) = τ (QuotientAddGroup.mk c) :=
    fun c hm => R.transferFilling_agree ℓ₁ hh₁ hdiag₁ hτ hW t hm
  constructor
  · intro hdis
    -- one of the two classes is filled; move the face to the filled `W`-cube
    have hfilled : transferFilling R.W L₁ L₂ t τ (QuotientAddGroup.mk b.1) = true ∨
        transferFilling R.W L₁ L₂ t τ
          (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2)) = true := by
      by_contra hno
      push_neg at hno
      simp only [Bool.not_eq_true] at hno
      exact hdis (hno.1.trans hno.2.symm)
    rcases hfilled with hf | hf
    · unfold transferFilling at hf
      simp only [decide_eq_true_eq] at hf
      obtain ⟨c'', hc'', hc''W, hmk⟩ := hf
      obtain ⟨y, hy, hby⟩ := cubeClass_eq_iff_translate.mp hmk.symm
      let b'' : Bond := (c'', b.2)
      have hb''W : IsWBond R.W b'' := isWBond_of_isWCube hc''W b.2
      have hm := meetsW_of_face hb''W
      have hdis'' : τ (QuotientAddGroup.mk b''.1) ≠
          τ (QuotientAddGroup.mk (b''.1 + TiltedIsing.unitVec b''.2)) := by
        rw [← hagree _ hm.1, ← hagree _ hm.2]
        have e1 : (QuotientAddGroup.mk (b''.1 + t) : CubeClass L₂) = QuotientAddGroup.mk b.1 := by
          apply cubeClass_eq_iff_translate.mpr
          refine ⟨-y, L₂.neg_mem hy, ?_⟩
          show c'' + t = b.1 + -y
          rw [hby]
          abel
        have e2 : (QuotientAddGroup.mk (b''.1 + TiltedIsing.unitVec b''.2 + t) : CubeClass L₂) =
            QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) := by
          apply cubeClass_eq_iff_translate.mpr
          refine ⟨-y, L₂.neg_mem hy, ?_⟩
          show c'' + TiltedIsing.unitVec b.2 + t = b.1 + TiltedIsing.unitVec b.2 + -y
          rw [hby]
          abel
        rw [e1, e2]
        exact hdis
      have hS : project L₁ b'' ∈ S := (hτ.2 b'').mp hdis''
      refine mem_transferSupport.mpr ⟨project L₁ b'', hS, ?_⟩
      rw [R.transferPlaquette_eq hb''W]
      apply project_eq_iff_translate.mpr
      refine ⟨-y, L₂.neg_mem hy, ?_⟩
      apply Prod.ext
      · show c'' + t = b.1 + -y
        rw [hby]
        abel
      · rfl
    · unfold transferFilling at hf
      simp only [decide_eq_true_eq] at hf
      obtain ⟨c'', hc'', hc''W, hmk⟩ := hf
      obtain ⟨y, hy, hby⟩ := cubeClass_eq_iff_translate.mp hmk.symm
      let b'' : Bond := (c'' - TiltedIsing.unitVec b.2, b.2)
      have hc''W' : IsWCube R.W (b''.1 + TiltedIsing.unitVec b''.2) := by
        simpa [b''] using hc''W
      have hb''W : IsWBond R.W b'' := isWBond_of_isWCube_succ b''.2 hc''W'
      have hm := meetsW_of_face hb''W
      have hdis'' : τ (QuotientAddGroup.mk b''.1) ≠
          τ (QuotientAddGroup.mk (b''.1 + TiltedIsing.unitVec b''.2)) := by
        rw [← hagree _ hm.1, ← hagree _ hm.2]
        have hb1 : b.1 = c'' + t + y - TiltedIsing.unitVec b.2 := eq_sub_of_add_eq hby
        have e1 : (QuotientAddGroup.mk (b''.1 + t) : CubeClass L₂) = QuotientAddGroup.mk b.1 := by
          apply cubeClass_eq_iff_translate.mpr
          refine ⟨-y, L₂.neg_mem hy, ?_⟩
          show c'' - TiltedIsing.unitVec b.2 + t = b.1 + -y
          rw [hb1]
          abel
        have e2 : (QuotientAddGroup.mk (b''.1 + TiltedIsing.unitVec b''.2 + t) : CubeClass L₂) =
            QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) := by
          apply cubeClass_eq_iff_translate.mpr
          refine ⟨-y, L₂.neg_mem hy, ?_⟩
          show c'' - TiltedIsing.unitVec b.2 + TiltedIsing.unitVec b.2 + t =
            b.1 + TiltedIsing.unitVec b.2 + -y
          rw [hby]
          abel
        rw [e1, e2]
        exact hdis
      have hS : project L₁ b'' ∈ S := (hτ.2 b'').mp hdis''
      refine mem_transferSupport.mpr ⟨project L₁ b'', hS, ?_⟩
      rw [R.transferPlaquette_eq hb''W]
      apply project_eq_iff_translate.mpr
      refine ⟨-y, L₂.neg_mem hy, ?_⟩
      have hb1 : b.1 = c'' + t + y - TiltedIsing.unitVec b.2 := eq_sub_of_add_eq hby
      apply Prod.ext
      · show c'' - TiltedIsing.unitVec b.2 + t = b.1 + -y
        rw [hb1]
        abel
      · rfl
  · intro hmem
    obtain ⟨q, hq, hqb⟩ := mem_transferSupport.mp hmem
    obtain ⟨hw, hwW⟩ := wLiftBond_spec (hW q hq)
    let a := wLiftBond R.W q
    have hm := meetsW_of_face hwW
    rw [← hw, R.transferPlaquette_eq hwW] at hqb
    obtain ⟨y, hy, hby⟩ := project_eq_iff_translate.mp hqb.symm
    have e1 : (QuotientAddGroup.mk b.1 : CubeClass L₂) = QuotientAddGroup.mk (a.1 + t) := by
      apply cubeClass_eq_iff_translate.mpr
      refine ⟨y, hy, ?_⟩
      rw [hby]
      simp [interfaceTranslateBond, a]
    have e2 : (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) : CubeClass L₂) =
        QuotientAddGroup.mk (a.1 + TiltedIsing.unitVec a.2 + t) := by
      apply cubeClass_eq_iff_translate.mpr
      refine ⟨y, hy, ?_⟩
      rw [hby]
      simp only [interfaceTranslateBond, a]
      abel
    rw [e1, e2, hagree _ hm.1, hagree _ hm.2]
    have hdis := (hτ.2 a).mpr (by rw [show project L₁ a = q from hw]; exact hq)
    exact hdis

end Filling

end ContourTransferRegion

end
end TiltedIsing.Impl.Ising

end
