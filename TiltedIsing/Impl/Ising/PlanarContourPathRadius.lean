-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PlanarContourRestrictedGasTV

import Mathlib.Tactic

/-! # Planar contour paths pay for leaving a window

The filling-diameter and touching estimates give a radius cost for every simple switching path
whose removed endpoint leaves the enlarged window (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

/-- The full-lattice radius-`r` neighborhood of a finite cube window. -/
@[expose] def planarCubeNeighborhood (A : Finset Cube) (r : ℕ) : Set Cube :=
  {x | ∃ v ∈ A, planarDistanceWithin v x r}

/-- The enlarged planar contour support: its filling, boundary anchors, and their unit
neighborhood (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
@[expose] def planarContourHat (γ : PlanarContour) : Set Cube :=
  {x | ∃ y ∈ planarContourRegion γ, planarDistanceWithin y x 1}

/-- Retain a contour in the restricted gas only if its enlarged support lies in the window
neighborhood. -/
@[expose] def planarContourAllowedNear (A : Finset Cube) (r : ℕ)
    (γ : PlanarContour) : Prop :=
  planarContourHat γ ⊆ planarCubeNeighborhood A r

/-- The finite smaller carrier obtained by restricting a finite planar gas to the enlarged
window. -/
@[expose] def planarContoursNear (S : Finset PlanarContour) (A : Finset Cube) (r : ℕ) :
    Finset PlanarContour :=
  S.filter (planarContourAllowedNear A r)

/-- The mass of every vertex in a generic simple carrier path. -/
def planarCarrierPathMass {S : Finset PlanarContour} (n : ℕ)
    (i : {γ : PlanarContour // γ ∈ S}) (q : ContourContinuation
      {γ : PlanarContour // γ ∈ S} n) : ℕ :=
  ∑ j : Fin (n + 1), planarContourSize
    ((contourPathVertex n i q j).val)

private theorem planarDistanceWithin_symm_local {x y : Cube} {r : ℕ}
    (h : planarDistanceWithin x y r) : planarDistanceWithin y x r := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨by simpa [abs_sub_comm] using h₁,
    by simpa [abs_sub_comm] using h₂,
    by simpa [abs_sub_comm] using h₃⟩

private theorem planarDistanceWithin_triangle_local {x y z : Cube} {r s : ℕ}
    (hxy : planarDistanceWithin x y r) (hyz : planarDistanceWithin y z s) :
    planarDistanceWithin x z (r + s) := by
  rcases hxy with ⟨hxy₁, hxy₂, hxy₃⟩
  rcases hyz with ⟨hyz₁, hyz₂, hyz₃⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [heq]
    calc
      |x.1 - y.1 + (y.1 - z.1)| ≤ |x.1 - y.1| + |y.1 - z.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₁ hyz₁
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.1 - z.2.1 = (x.2.1 - y.2.1) + (y.2.1 - z.2.1) := by ring
    rw [heq]
    calc
      |x.2.1 - y.2.1 + (y.2.1 - z.2.1)| ≤
          |x.2.1 - y.2.1| + |y.2.1 - z.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₂ hyz₂
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.2 - z.2.2 = (x.2.2 - y.2.2) + (y.2.2 - z.2.2) := by ring
    rw [heq]
    calc
      |x.2.2 - y.2.2 + (y.2.2 - z.2.2)| ≤
          |x.2.2 - y.2.2| + |y.2.2 - z.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₃ hyz₃
      _ = ((r + s : ℕ) : ℤ) := by simp

private theorem planarContourSize_pos_local (γ : PlanarContour) :
    1 ≤ planarContourSize γ := by
  let S := planarFillingBoundary γ.filling
  letI : Fintype ↥S := γ.boundary_finite.fintype
  have hpos : 0 < Fintype.card ↥S := Fintype.card_pos_iff.mpr
    ⟨⟨γ.boundary_nonempty.choose, γ.boundary_nonempty.choose_spec⟩⟩
  have hcard : Fintype.card ↥S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsize : 0 < planarContourSize γ := by
    dsimp [planarContourSize, S]
    rw [← hcard]
    exact hpos
  exact Nat.succ_le_iff.mpr hsize

private theorem planarPlaquetteAdj_distance_le_two_local {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : planarDistanceWithin p.1 q.1 2 := by
  rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
  rcases hp with hp | hp | hp | hp <;>
    rcases hq with hq | hq | hq | hq
  all_goals
    subst p
    subst q
    fin_cases i <;> fin_cases j <;>
      norm_num [planarDistanceWithin, TiltedIsing.unitVec]

private theorem planarContourIncompatible_anchors_near (γ δ : PlanarContour)
    (h : planarContourIncompatible γ δ) :
    ∃ p ∈ planarFillingBoundary γ.filling,
      ∃ q ∈ planarFillingBoundary δ.filling,
        planarDistanceWithin p.1 q.1 2 := by
  rcases h with ⟨p, hp, q, hq, htouch⟩
  refine ⟨p, hp, q, hq, ?_⟩
  rcases htouch with heq | hadj
  · subst q
    simp [planarDistanceWithin]
  · change p ≠ q ∧ (TiltedIsing.PlaquetteAdj p q ∨ TiltedIsing.PlaquetteAdj q p) at hadj
    rcases hadj with ⟨_, hrel | hrel⟩
    · exact planarPlaquetteAdj_distance_le_two_local hrel
    · exact planarDistanceWithin_symm_local
        (planarPlaquetteAdj_distance_le_two_local hrel)

private theorem planarCarrierPathMass_succ {S : Finset PlanarContour} (n : ℕ)
    (i δ : {γ : PlanarContour // γ ∈ S}) (q : ContourContinuation
      {γ : PlanarContour // γ ∈ S} n) :
    planarCarrierPathMass (n + 1) i (δ, q) =
      planarContourSize i.val + planarCarrierPathMass n δ q := by
  simp [planarCarrierPathMass, contourPathVertex, contourContinuationTuple,
    Fin.sum_univ_succ]

private theorem planarCarrierPathMass_pos {S : Finset PlanarContour} :
    ∀ (n : ℕ) (i : {γ : PlanarContour // γ ∈ S})
      (q : ContourContinuation {γ : PlanarContour // γ ∈ S} n),
      1 ≤ planarCarrierPathMass n i q := by
  intro n
  induction n with
  | zero =>
      intro i q
      have hm := planarContourSize_pos_local i.val
      simpa [planarCarrierPathMass, contourPathVertex] using hm
  | succ n ih =>
      intro i q
      cases q with
      | mk δ q =>
          rw [planarCarrierPathMass_succ]
          have hi := planarContourSize_pos_local i.val
          have ht := ih δ q
          omega

/-- The Euclidean window distance across any ordered touching path is at most sixteen times
the sum of its contour sizes. -/
private theorem planarCarrierPathRegionDistance {S : Finset PlanarContour} :
    ∀ (n : ℕ) (i : {γ : PlanarContour // γ ∈ S})
      (q : ContourContinuation {γ : PlanarContour // γ ∈ S} n),
      (i :: contourContinuationList n q).IsChain
        (fun γ δ => planarContourIncompatible γ.val δ.val) →
      ∀ x ∈ planarContourRegion i.val,
        ∀ y ∈ planarContourRegion (contourContinuationLast n i q).val,
          planarDistanceWithin x y (16 * planarCarrierPathMass n i q) := by
  intro n
  induction n with
  | zero =>
      intro i q hchain x hx y hy
      have hdiam := planarContourRegion_diameter i.val x hx y hy
      have hm := planarContourSize_pos_local i.val
      have hmass : planarCarrierPathMass 0 i q = planarContourSize i.val := by
        simp [planarCarrierPathMass, contourPathVertex]
      rw [hmass]
      exact planarDistanceWithin_mono hdiam (by omega)
  | succ n ih =>
      intro i q hchain x hx y hy
      cases q with
      | mk δ q =>
          have hc := List.isChain_cons_cons.mp hchain
          obtain ⟨p, hp, qface, hqface, hnear⟩ :=
            planarContourIncompatible_anchors_near i.val δ.val hc.1
          have hxp : planarDistanceWithin x p.1 (12 * planarContourSize i.val) :=
            planarContourRegion_diameter i.val x hx p.1
              (Or.inr ⟨p, hp, rfl⟩)
          have hqregion : qface.1 ∈ planarContourRegion δ.val :=
            Or.inr ⟨qface, hqface, rfl⟩
          have htail := ih δ q hc.2 qface.1 hqregion y hy
          have hfirst := planarDistanceWithin_triangle_local hxp hnear
          have hwhole := planarDistanceWithin_triangle_local hfirst htail
          have hmi := planarContourSize_pos_local i.val
          have hmass := planarCarrierPathMass_succ n i δ q
          rw [hmass]
          exact planarDistanceWithin_mono hwhole (by omega)

/-- Any simple carrier path that starts at a filling meeting `A` and ends at a contour whose
enlarged support leaves the radius-`r` neighborhood has total mass at least `r/18`. -/
theorem planarRemovedPathMass_ge_radius
    {S : Finset PlanarContour} (A : Finset Cube) (r : ℕ)
    (removed : Set {γ : PlanarContour // γ ∈ S})
    (d : ContourGas.SimpleCarrierPathData (G := fullLatticeContourGas)
      S A (fun v γ => γ.filling v = true) removed)
    (hremovedAway : ∀ γ : {γ : PlanarContour // γ ∈ S},
      γ ∈ removed → ¬ planarContourAllowedNear A r γ.val) :
    r ≤ 18 * planarCarrierPathMass d.1.val d.2.2.1 d.2.2.2.1 := by
  classical
  let n := d.1.val
  let i := d.2.2.1
  let q := d.2.2.2.1
  have hsimple := d.2.2.2.property
  have hroot := hsimple.2.2.2.1
  have hchain : (i :: contourContinuationList n q).IsChain
      (fun γ δ => planarContourIncompatible γ.val δ.val) := by
    exact (List.IsChain.iff (fun (a b : {γ : PlanarContour // γ ∈ S}) =>
      (planarContourIncompatible_iff_not_compatible a.val b.val).symm)).mp
        hsimple.2.2.1
  have hroot' : ∃ v ∈ A, i.val.filling v = true := hroot
  obtain ⟨v, hvA, hvfill⟩ := hroot'
  have hvin : v ∈ planarContourRegion i.val := Or.inl hvfill
  let endpoint := contourContinuationLast n i q
  have hnotAllowed : ¬ planarContourAllowedNear A r endpoint.val := by
    have hmem : endpoint ∈ removed := by
      dsimp [endpoint]
      exact hsimple.2.2.2.2.1
    exact hremovedAway endpoint hmem
  obtain ⟨y, hyhat, hyoutside⟩ := Set.not_subset.mp hnotAllowed
  change ∃ z ∈ planarContourRegion endpoint.val, planarDistanceWithin z y 1 at hyhat
  obtain ⟨z, hzregion, hzy⟩ := hyhat
  have hpath := planarCarrierPathRegionDistance n i q hchain v hvin z hzregion
  have hdist := planarDistanceWithin_triangle_local hpath hzy
  have hmassPos := planarCarrierPathMass_pos n i q
  by_contra hrad
  have hlarge : 18 * planarCarrierPathMass n i q < r := Nat.lt_of_not_ge hrad
  have hle : 16 * planarCarrierPathMass n i q + 1 ≤
      18 * planarCarrierPathMass n i q := by omega
  have hleR : 16 * planarCarrierPathMass n i q + 1 ≤ r := le_trans hle hlarge.le
  have hdistR := planarDistanceWithin_mono hdist hleR
  exact hyoutside ⟨v, hvA, hdistR⟩

private def planarCarrierActivity (β : ℝ) {S : Finset PlanarContour}
    (γ : {γ : PlanarContour // γ ∈ S}) : ℝ :=
  planarContourPathActivity β γ.val

def planarCarrierTransfer (β : ℝ) (S : Finset PlanarContour) :
    {γ : PlanarContour // γ ∈ S} → {γ : PlanarContour // γ ∈ S} → ℝ :=
  fun γ δ => if planarContourIncompatible γ.val δ.val then
    planarContourPathActivity β δ.val else 0

private theorem planarContourPathActivity_eq_exp (β : ℝ) (γ : PlanarContour) :
    planarContourPathActivity β γ =
      Real.exp (-(7 * β / 8) * (planarContourSize γ : ℝ)) := by
  dsimp [planarContourPathActivity, planarContourActivity]
  rw [← Real.exp_add]
  congr 1
  ring

/-- The planar path activity at `β` pays an exponential radius factor on every simple path
whose removed endpoint leaves the enlarged neighborhood. -/
theorem planarCarrierPathTransferWeight_radiusFactor
    {S : Finset PlanarContour} {A : Finset Cube} {r : ℕ}
    {removed : Set {γ : PlanarContour // γ ∈ S}}
    (hremovedAway : ∀ γ : {γ : PlanarContour // γ ∈ S},
      γ ∈ removed → ¬ planarContourAllowedNear A r γ.val)
    (β : ℝ) (hβ : 0 ≤ β)
    (d : ContourGas.SimpleCarrierPathData (G := fullLatticeContourGas)
      S A (fun v γ => γ.filling v = true) removed) :
    ContourGas.simpleCarrierPathTransferWeight
        (fun γ => planarContourPathActivity β γ.val)
        (planarCarrierTransfer β S) d ≤
      Real.exp (-(7 / 288 : ℝ) * β * r) *
        ContourGas.simpleCarrierPathTransferWeight
          (fun γ => planarContourPathActivity (β / 2) γ.val)
          (planarCarrierTransfer (β / 2) S) d := by
  have hmassNat := planarRemovedPathMass_ge_radius A r removed d hremovedAway
  have hmassReal : (r : ℝ) ≤ 18 *
      ContourGas.simpleCarrierPathMass (fun γ => (planarContourSize γ : ℝ)) d := by
    rw [show ContourGas.simpleCarrierPathMass
        (fun γ => (planarContourSize γ : ℝ)) d =
          (planarCarrierPathMass d.1.val d.2.2.1 d.2.2.2.1 : ℝ) by
            simp [ContourGas.simpleCarrierPathMass, planarCarrierPathMass, Nat.cast_sum]
            rfl]
    exact_mod_cast hmassNat
  have hstepβ (γ δ : {γ : PlanarContour // γ ∈ S})
      (h : ¬ ContourGas.Compatible fullLatticeContourGas γ.val δ.val) :
      planarCarrierTransfer β S γ δ = planarContourPathActivity β δ.val := by
    have hi := (planarContourIncompatible_iff_not_compatible γ.val δ.val).mpr h
    simp [planarCarrierTransfer, hi]
  have hstepHalf (γ δ : {γ : PlanarContour // γ ∈ S})
      (h : ¬ ContourGas.Compatible fullLatticeContourGas γ.val δ.val) :
      planarCarrierTransfer (β / 2) S γ δ =
        planarContourPathActivity (β / 2) δ.val := by
    have hi := (planarContourIncompatible_iff_not_compatible γ.val δ.val).mpr h
    simp [planarCarrierTransfer, hi]
  have hweightβ := ContourGas.simpleCarrierPathTransferWeight_eq_exp_mass
    (fun γ => (planarContourSize γ : ℝ)) (7 * β / 8)
    (planarContourPathActivity β) (fun γ => planarContourPathActivity_eq_exp β γ)
    (planarCarrierTransfer β S) hstepβ d
  have hweightHalf := ContourGas.simpleCarrierPathTransferWeight_eq_exp_mass
    (fun γ => (planarContourSize γ : ℝ)) (7 * (β / 2) / 8)
    (planarContourPathActivity (β / 2))
    (fun γ => planarContourPathActivity_eq_exp (β / 2) γ)
    (planarCarrierTransfer (β / 2) S) hstepHalf d
  rw [hweightβ, hweightHalf]
  have hrad := mul_le_mul_of_nonneg_left hmassReal
    (show 0 ≤ (7 / 288 : ℝ) * β by positivity)
  have harg : -(7 * β / 8) *
      ContourGas.simpleCarrierPathMass (fun γ => (planarContourSize γ : ℝ)) d ≤
      (-(7 / 288 : ℝ) * β * r) -
        (7 * (β / 2) / 8) *
          ContourGas.simpleCarrierPathMass (fun γ => (planarContourSize γ : ℝ)) d := by
    nlinarith
  calc
    _ ≤ Real.exp ((-(7 / 288 : ℝ) * β * r) -
        (7 * (β / 2) / 8) *
          ContourGas.simpleCarrierPathMass (fun γ => (planarContourSize γ : ℝ)) d) :=
      Real.exp_le_exp.mpr harg
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

end TiltedIsing.Impl.Ising
end

