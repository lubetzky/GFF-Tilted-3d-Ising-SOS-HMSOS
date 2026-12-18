-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourCopy
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationSameCylinder

import Mathlib.Tactic

/-!
# The lifted pattern component as a contour-copying region

For a connected partial matching `P` contained in two torus matchings `M` and `N`, and a chosen
component `P̃` of its planar lift, `P̃` satisfies the axioms of `ContourTransferRegion` for the
period lattices `Γ_M` and `Γ_N` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]): a diagonal period which
moves a triangle of `P̃` into `P̃` lies in the stabilizer `H_P`, and the two period maps agree on
`H_P` (`periodMapStabilizer`). When `H_P = {0}` the same holds for `Γ_M` and the trivial lattice
of the plane (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]).

The module also records the diagonal heights of the proof of Proposition 6.25 [`prop:ising-contour-kernel`] as additive maps and the closed
form of the anchoring translation of `def:interface-perturbation`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder

noncomputable section

/-! ### Lattice components -/

section Components

variable {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) (root : P.liftSupport)

theorem liftSupport_translate {e : HexCoord} (he : e ∈ L) {v : HexVertex}
    (hv : v ∈ P.liftSupport) : translateHex e v ∈ P.liftSupport := by
  have hq : quotientHex L (translateHex e v) = quotientHex L v := by
    apply Prod.ext
    · change (QuotientAddGroup.mk (v.1 + e) : HexCoord ⧸ L) = QuotientAddGroup.mk v.1
      rw [QuotientAddGroup.eq]
      simpa using L.neg_mem he
    · rfl
  change quotientHex L (translateHex e v) ∈ P.support
  rw [hq]
  exact hv

/-- Translation by a diagonal period acts on the induced graph of the lifted support. -/
def liftSupportTranslateHom {e : HexCoord} (he : e ∈ L) :
    honeycomb.induce P.liftSupport →g honeycomb.induce P.liftSupport where
  toFun v := ⟨translateHex e v.1, liftSupport_translate P he v.2⟩
  map_rel' := by
    intro u v huv
    exact honeycomb_adj_translateHex e huv

/-- If a diagonal period moves one triangle of the component into it, it maps the whole
component into itself. -/
theorem liftComponent_translate_of_meet {e : HexCoord} (he : e ∈ L) {v : HexVertex}
    (hv : v ∈ P.liftComponent root) (hv' : translateHex e v ∈ P.liftComponent root)
    {w : HexVertex} (hw : w ∈ P.liftComponent root) :
    translateHex e w ∈ P.liftComponent root := by
  obtain ⟨hvS, hrv⟩ := hv
  obtain ⟨hv'S, hrv'⟩ := hv'
  obtain ⟨hwS, hrw⟩ := hw
  have hvw : (honeycomb.induce P.liftSupport).Reachable ⟨v, hvS⟩ ⟨w, hwS⟩ :=
    hrv.symm.trans hrw
  have hmap := hvw.map (liftSupportTranslateHom P he)
  refine ⟨liftSupport_translate P he hwS, ?_⟩
  exact hrv'.trans hmap

/-- **Stabilizer criterion.** A diagonal period which moves one triangle of the component into
the component belongs to the stabilizer `H_P`. -/
theorem mem_componentStabilizer_of_meet {e : HexCoord} (he : e ∈ L) {v : HexVertex}
    (hv : v ∈ P.liftComponent root) (hv' : translateHex e v ∈ P.liftComponent root) :
    (⟨e, he⟩ : L) ∈ P.componentStabilizer root := by
  intro w
  constructor
  · intro hw
    have hneg : -e ∈ L := L.neg_mem he
    have hback : translateHex (-e) (translateHex e v) = v := by
      rcases v with ⟨p, b⟩
      simp [translateHex]
    have h := liftComponent_translate_of_meet P root hneg hv' (by rw [hback]; exact hv) hw
    have hw' : translateHex (-e) (translateHex e w) = w := by
      rcases w with ⟨p, b⟩
      simp [translateHex]
    rwa [hw'] at h
  · intro hw
    exact liftComponent_translate_of_meet P root he hv hv' hw

theorem liftComponent_subset_liftSupport : P.liftComponent root ⊆ P.liftSupport := by
  rintro v ⟨hv, -⟩
  exact hv

theorem liftComponent_closed {v w : HexVertex} (hv : v ∈ P.liftComponent root)
    (hw : w ∈ P.liftSupport) (hvw : honeycomb.Adj v w) : w ∈ P.liftComponent root := by
  obtain ⟨hvS, hrv⟩ := hv
  refine ⟨hw, hrv.trans ?_⟩
  exact SimpleGraph.Adj.reachable (G := honeycomb.induce P.liftSupport)
    (u := ⟨v, hvS⟩) (v := ⟨w, hw⟩) hvw

end Components

/-! ### Period lattices of matching sectors -/

theorem contourSectorLattice_mem_iff (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x : Cube) :
    x ∈ contourSectorLattice n Θ₁ Θ₂ M ↔
      ∃ e : diagonalLattice n Θ₁ Θ₂,
        matchingPeriodHom (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M) e = x :=
  Iff.rfl

theorem diagProj_matchingPeriodHom {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (e : L) : diagProj (matchingPeriodHom M e) = e.val :=
  matchingPeriodHom_projection M e

/-- The region `P̃` for copying contours from `ℤ³/Γ_M` to `ℤ³/Γ_N`. -/
def patternTransferRegion (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn N)) (root : P.liftSupport) :
    ContourTransferRegion (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorLattice n Θ₁ Θ₂ N) where
  W := P.liftComponent root
  Lift := P.liftSupport
  W_sub := liftComponent_subset_liftSupport P root
  periodic := by
    intro x hx v hv
    rcases hx with hx | hx
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M x).mp hx
      rw [diagProj_matchingPeriodHom]
      exact liftSupport_translate P e.2 hv
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn N x).mp hx
      rw [diagProj_matchingPeriodHom]
      exact liftSupport_translate P e.2 hv
  component := fun v w hv hw hvw => liftComponent_closed P root hv hw hvw
  ident := by
    have hstab := periodMapStabilizer P hconn _ _ hM hN root
    intro x hx hmeet
    obtain ⟨v, hv, hv'⟩ := hmeet
    rcases hx with hx | hx
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M x).mp hx
      rw [diagProj_matchingPeriodHom] at hv'
      have hH := mem_componentStabilizer_of_meet P root e.2 hv hv'
      refine ⟨fun _ => ?_, fun _ => hx⟩
      apply (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn N _).mpr
      exact ⟨e, (hstab ⟨⟨e.1, e.2⟩, hH⟩).symm⟩
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn N x).mp hx
      rw [diagProj_matchingPeriodHom] at hv'
      have hH := mem_componentStabilizer_of_meet P root e.2 hv hv'
      refine ⟨fun _ => hx, fun _ => ?_⟩
      apply (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M _).mpr
      exact ⟨e, hstab ⟨⟨e.1, e.2⟩, hH⟩⟩
  stab := by
    intro x hx hmeet w
    obtain ⟨v, hv, hv'⟩ := hmeet
    rcases hx with hx | hx
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M x).mp hx
      rw [diagProj_matchingPeriodHom] at hv' ⊢
      exact mem_componentStabilizer_of_meet P root e.2 hv hv' w
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn N x).mp hx
      rw [diagProj_matchingPeriodHom] at hv' ⊢
      exact mem_componentStabilizer_of_meet P root e.2 hv hv' w

/-- The region `P̃` for copying contours from `ℤ³/Γ_M` to the plane, when `H_P = {0}`. -/
def patternPlanarTransferRegion (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport)
    (htrivial : P.componentStabilizer root = ⊥) :
    ContourTransferRegion (contourSectorLattice n Θ₁ Θ₂ M) ⊥ where
  W := P.liftComponent root
  Lift := P.liftSupport
  W_sub := liftComponent_subset_liftSupport P root
  periodic := by
    intro x hx v hv
    rcases hx with hx | hx
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M x).mp hx
      rw [diagProj_matchingPeriodHom]
      exact liftSupport_translate P e.2 hv
    · rw [AddSubgroup.mem_bot] at hx
      subst hx
      rw [show diagProj (0 : Cube) = 0 from rfl, translateHex_zero']
      exact hv
  component := fun v w hv hw hvw => liftComponent_closed P root hv hw hvw
  ident := by
    intro x hx hmeet
    obtain ⟨v, hv, hv'⟩ := hmeet
    rcases hx with hx | hx
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M x).mp hx
      rw [diagProj_matchingPeriodHom] at hv'
      have hH := mem_componentStabilizer_of_meet P root e.2 hv hv'
      rw [htrivial, AddSubgroup.mem_bot] at hH
      have he : e = 0 := Subtype.ext (congrArg Subtype.val hH)
      subst he
      simp
    · rw [AddSubgroup.mem_bot] at hx
      subst hx
      simp
  stab := by
    intro x hx hmeet w
    obtain ⟨v, hv, hv'⟩ := hmeet
    rcases hx with hx | hx
    · obtain ⟨e, rfl⟩ := (contourSectorLattice_mem_iff n Θ₁ Θ₂ hn M x).mp hx
      rw [diagProj_matchingPeriodHom] at hv' ⊢
      exact mem_componentStabilizer_of_meet P root e.2 hv hv' w
    · rw [AddSubgroup.mem_bot] at hx
      subst hx
      rw [show diagProj (0 : Cube) = 0 from rfl, translateHex_zero']

/-! ### Diagonal heights as additive maps -/

/-- The diagonal height `ℓ(x) = ρ·x` of a matching sector (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]) as an additive map. -/
def diagonalHeightHom (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    Cube →+ ℝ where
  toFun := diagonalHeightFunction n Θ₁ Θ₂ M
  map_zero' := by simp [diagonalHeightFunction]
  map_add' x y := by
    simp only [diagonalHeightFunction, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem diagonalHeightHom_unitVec_nonneg (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (j : Fin 3) :
    0 ≤ diagonalHeightHom n Θ₁ Θ₂ M (TiltedIsing.unitVec j) := by
  have h (i : Fin 3) : 0 ≤ diagonalFaceDensity n Θ₁ Θ₂ M i := by
    unfold diagonalFaceDensity
    positivity
  change 0 ≤ diagonalHeightFunction n Θ₁ Θ₂ M (TiltedIsing.unitVec j)
  fin_cases j <;> simp [diagonalHeightFunction, TiltedIsing.unitVec, h]

theorem diagonalHeightHom_diag (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    diagonalHeightHom n Θ₁ Θ₂ M ((1, 1, 1) : Cube) = 1 :=
  (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1

theorem diagonalHeightHom_period (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x : Cube)
    (hx : x ∈ contourSectorLattice n Θ₁ Θ₂ M) : diagonalHeightHom n Θ₁ Θ₂ M x = 0 :=
  (diagonal_height_function_node n Θ₁ Θ₂ M).1 ⟨x, hx⟩

theorem contourSectorHeight_mk_hom (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x : Cube) :
    contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk x) = diagonalHeightHom n Θ₁ Θ₂ M x :=
  contourSectorHeight_mk n Θ₁ Θ₂ M x

/-! ### The anchoring translation -/

theorem interfaceAnchoredPeriodTranslation_eq {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (p : HexCoord) (height : ℤ) (d : L) :
    interfaceAnchoredPeriodTranslation M p height d =
      (height - matchingHeight M p) • ((1, 1, 1) : Cube) + matchingPeriodHom M d := by
  unfold interfaceAnchoredPeriodTranslation matchingFaceCube
  simp only [matchingCube]
  ext <;> simp <;> ring

end
end TiltedIsing.Impl.Ising

end
