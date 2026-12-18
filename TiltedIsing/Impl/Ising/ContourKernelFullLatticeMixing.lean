-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeLocalLimit
public import TiltedIsing.Impl.Ising.ContourKernelMixingGas
public import TiltedIsing.Impl.Tetris.DotArrow

import Mathlib.Tactic

/-! # Product factorization for separated full-lattice contour windows

The planar full-lattice local contour gas factors over separated windows, matching the
finite-cylinder product step in `prop:ising-contour-kernel#mixing`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem fullLatticeMixing_distance_symm {x y : Cube} {r : ℕ}
    (h : planarDistanceWithin x y r) : planarDistanceWithin y x r := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨by simpa [abs_sub_comm] using h₁,
    by simpa [abs_sub_comm] using h₂,
    by simpa [abs_sub_comm] using h₃⟩

private theorem fullLatticeMixing_distance_triangle {x y z : Cube} {r s : ℕ}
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

private theorem fullLatticeMixing_plaquetteAdj_distance {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : planarDistanceWithin p.1 q.1 2 := by
  rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
  rcases hp with hp | hp | hp | hp <;>
    rcases hq with hq | hq | hq | hq
  all_goals
    subst p
    subst q
    fin_cases i <;> fin_cases j <;>
      norm_num [planarDistanceWithin, TiltedIsing.unitVec]

private theorem fullLatticeMixing_plaquetteAdj_symm {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : TiltedIsing.PlaquetteAdj q p := by
  rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
  exact ⟨hne.symm, c, i, j, hij, hq, hp⟩

private theorem fullLatticeMixing_incompatible_anchor_distance
    {p q : Bond}
    (h : p = q ∨ (planarPlaquetteGraph.Adj p q)) :
    planarDistanceWithin p.1 q.1 2 := by
  rcases h with heq | hadj
  · subst q
    exact ⟨by simp [planarDistanceWithin], by simp [planarDistanceWithin],
      by simp [planarDistanceWithin]⟩
  · change p ≠ q ∧ (TiltedIsing.PlaquetteAdj p q ∨ TiltedIsing.PlaquetteAdj q p) at hadj
    rcases hadj with ⟨_, hpq | hqp⟩
    · exact fullLatticeMixing_plaquetteAdj_distance hpq
    · exact fullLatticeMixing_plaquetteAdj_distance
        (fullLatticeMixing_plaquetteAdj_symm hqp)

private theorem fullLatticeMixing_local_no_foreign_filling
    (reference : Cube → Bool) (A B : Finset Cube) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ planarDistanceWithin a b (2 * r + 4))
    {γ : PlanarContour} (hγ : γ ∈ fullLatticeReferenceLocalContours reference B r)
    {v : Cube} (hv : v ∈ A) (hfill : γ.filling v = true) : False := by
  have hnear : planarContourAllowedNear B r γ :=
    ((mem_fullLatticeReferenceLocalContours reference B r γ).mp hγ).2
  have hvregion : v ∈ planarContourRegion γ := Or.inl hfill
  have hvhat : v ∈ planarContourHat γ := by
    refine ⟨v, hvregion, ?_⟩
    exact ⟨by simp [planarDistanceWithin], by simp [planarDistanceWithin],
      by simp [planarDistanceWithin]⟩
  obtain ⟨b, hb, hvb⟩ := hnear hvhat
  exact hsep v hv b hb
    (planarDistanceWithin_mono (fullLatticeMixing_distance_symm hvb) (by omega))

private theorem fullLatticeMixing_localContours_separated
    (reference : Cube → Bool) (A B : Finset Cube) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ planarDistanceWithin a b (2 * r + 4)) :
    Disjoint (fullLatticeReferenceLocalContours reference A r)
        (fullLatticeReferenceLocalContours reference B r) ∧
      ∀ γ ∈ fullLatticeReferenceLocalContours reference A r,
        ∀ δ ∈ fullLatticeReferenceLocalContours reference B r,
          Compatible fullLatticeContourGas γ δ := by
  classical
  let UA := fullLatticeReferenceLocalContours reference A r
  let UB := fullLatticeReferenceLocalContours reference B r
  have hnearA {γ : PlanarContour} (hγ : γ ∈ UA) :
      planarContourAllowedNear A r γ :=
    ((mem_fullLatticeReferenceLocalContours reference A r γ).mp hγ).2
  have hnearB {γ : PlanarContour} (hγ : γ ∈ UB) :
      planarContourAllowedNear B r γ :=
    ((mem_fullLatticeReferenceLocalContours reference B r γ).mp hγ).2
  have hanchorA {γ : PlanarContour} (hγ : γ ∈ UA)
      {p : Bond} (hp : p ∈ planarFillingBoundary γ.filling) :
      ∃ a ∈ A, planarDistanceWithin a p.1 r := by
    have hregion : p.1 ∈ planarContourRegion γ := Or.inr ⟨p, hp, rfl⟩
    have hhat : p.1 ∈ planarContourHat γ := by
      exact ⟨p.1, hregion, ⟨by simp [planarDistanceWithin],
        by simp [planarDistanceWithin], by simp [planarDistanceWithin]⟩⟩
    exact hnearA hγ hhat
  have hanchorB {γ : PlanarContour} (hγ : γ ∈ UB)
      {p : Bond} (hp : p ∈ planarFillingBoundary γ.filling) :
      ∃ b ∈ B, planarDistanceWithin b p.1 r := by
    have hregion : p.1 ∈ planarContourRegion γ := Or.inr ⟨p, hp, rfl⟩
    have hhat : p.1 ∈ planarContourHat γ := by
      exact ⟨p.1, hregion, ⟨by simp [planarDistanceWithin],
        by simp [planarDistanceWithin], by simp [planarDistanceWithin]⟩⟩
    exact hnearB hγ hhat
  have hcross : ∀ γ ∈ UA, ∀ δ ∈ UB, ¬ planarContourIncompatible γ δ := by
    intro γ hγ δ hδ hinc
    obtain ⟨p, hp, q, hq, htouch⟩ := hinc
    obtain ⟨a, ha, hap⟩ := hanchorA hγ hp
    obtain ⟨b, hb, hbq⟩ := hanchorB hδ hq
    have hpq := fullLatticeMixing_incompatible_anchor_distance htouch
    have hab := fullLatticeMixing_distance_triangle
      (fullLatticeMixing_distance_triangle
        hap hpq)
      (fullLatticeMixing_distance_symm hbq)
    exact hsep a ha b hb (planarDistanceWithin_mono hab (by omega))
  constructor
  · apply Finset.disjoint_left.mpr
    intro γ hγA hγB
    have hpne := γ.boundary_nonempty
    obtain ⟨p, hp⟩ := hpne
    obtain ⟨a, ha, hap⟩ := hanchorA hγA hp
    obtain ⟨b, hb, hbp⟩ := hanchorB hγB hp
    have hab := fullLatticeMixing_distance_triangle
      hap (fullLatticeMixing_distance_symm hbp)
    exact hsep a ha b hb (planarDistanceWithin_mono hab (by omega))
  · intro γ hγ δ hδ
    have hnot : ¬ planarContourIncompatible γ δ := hcross γ hγ δ hδ
    by_contra hcomp
    exact hnot ((planarContourIncompatible_iff_not_compatible γ δ).mpr hcomp)

private theorem fullLatticeMixing_window_union_left
    (reference : Cube → Bool) (A B : Finset Cube) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ planarDistanceWithin a b (2 * r + 4))
    (X Y : Finset PlanarContour)
    (hX : X ⊆ fullLatticeReferenceLocalContours reference A r)
    (hY : Y ⊆ fullLatticeReferenceLocalContours reference B r) :
    planarContourWindowSpins reference A (X ∪ Y) =
      planarContourWindowSpins reference A X := by
  classical
  funext v
  apply congrArg (fun b => Bool.xor (reference v) b)
  have hfilter :
      (X ∪ Y).filter (fun γ => γ.filling v = true) =
        X.filter (fun γ => γ.filling v = true) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hγ | hγ, hfill⟩
      · exact ⟨hγ, hfill⟩
      · have hfalse := fullLatticeMixing_local_no_foreign_filling
          reference A B r hsep (hY hγ) v.property hfill
        exact False.elim hfalse
    · rintro ⟨hγ, hfill⟩
      exact ⟨Or.inl hγ, hfill⟩
  simp [planarContourWindowSpins, hfilter]

/-- The expectation of two separated local spin observables factors under the union of their
reference-compatible planar contour gases. Source: the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem fullLatticeReferenceLocalGas_expectation_mul
    (β : ℝ) (reference : Cube → Bool) (A B : Finset Cube) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ planarDistanceWithin a b (2 * r + 4))
    (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ) :
    let UA := fullLatticeReferenceLocalContours reference A r
    let UB := fullLatticeReferenceLocalContours reference B r
    let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
    ContourGas.expectation (ContourGas.finiteLaw (G := fullLatticeContourGas) z (UA ∪ UB))
        (fun X => f (planarContourWindowSpins reference A X) *
          g (planarContourWindowSpins reference B X)) =
      ContourGas.expectation (ContourGas.finiteLaw (G := fullLatticeContourGas) z UA)
        (fun X => f (planarContourWindowSpins reference A X)) *
      ContourGas.expectation (ContourGas.finiteLaw (G := fullLatticeContourGas) z UB)
        (fun X => g (planarContourWindowSpins reference B X)) := by
  classical
  dsimp
  let UA := fullLatticeReferenceLocalContours reference A r
  let UB := fullLatticeReferenceLocalContours reference B r
  let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
  obtain ⟨hdis, hcross⟩ := fullLatticeMixing_localContours_separated reference A B r hsep
  let fObs : Finset PlanarContour → ℝ :=
    fun X => f (planarContourWindowSpins reference A X)
  let gObs : Finset PlanarContour → ℝ :=
    fun X => g (planarContourWindowSpins reference B X)
  change ContourGas.expectation (ContourGas.finiteLaw
      (G := fullLatticeContourGas) z (UA ∪ UB))
      (fun X => fObs X * gObs X) =
    ContourGas.expectation (ContourGas.finiteLaw
      (G := fullLatticeContourGas) z UA) fObs *
    ContourGas.expectation (ContourGas.finiteLaw
      (G := fullLatticeContourGas) z UB) gObs
  exact @ContourGas.splitGasFamily_expectation_mul fullLatticeContourGas UA UB
    hdis hcross z fObs gObs
    (by
      intro X hX Y hY
      dsimp [fObs]
      congr 1
      exact fullLatticeMixing_window_union_left reference A B r hsep X Y hX hY)
    (by
      intro X hX Y hY
      dsimp [gObs]
      congr 1
      have hleft := fullLatticeMixing_window_union_left reference B A r
        (fun b hb a ha hab => hsep a ha b hb (fullLatticeMixing_distance_symm hab))
        Y X hY hX
      have hcomm : X ∪ Y = Y ∪ X := by ext γ; simp [or_comm]
      rw [hcomm]
      exact hleft)

/- Statement — `fullLatticeReferenceLocalGas_expectation_mul`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim statement: the declaration above.

- `A,B` are the two finite spin windows and `r` their local contour radius.
- `hsep` rules out an anchor distance of `2r+4`, accounting for both radii and the reach-two
  incompatibility relation.
- `UA,UB` are the compatible finite planar contour gases near their respective windows.
- The conclusion is exact product factorization of the two spin-observable expectations under
  the union gas. -/

end TiltedIsing.Impl.Ising
end
