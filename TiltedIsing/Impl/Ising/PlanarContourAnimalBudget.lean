-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FillingGeometryPlanar
public import TiltedIsing.Impl.Combinatorics.ConnectedSets
public import TiltedIsing.Impl.Ising.ContourSeriesBounds
public import TiltedIsing.Impl.Ising.AnimalSeriesSum

import Mathlib.Tactic

/-! # Planar contour animal and activity bounds

The planar carrier has the same plaquette degree and touching relation as the cylinder carrier.
This module proves the rooted animal and ancestor estimates directly for `PlanarContour`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Combinatorics
open scoped BigOperators

namespace TiltedIsing.Impl.Ising
attribute [local instance] Classical.propDecidable

private def planarLocalCandidate (b : Bond) (j : Fin 3) (k : Fin 6) : Bond :=
  if k.val = 0 then (b.1, j)
  else if k.val = 1 then (b.1 + TiltedIsing.unitVec j, b.2)
  else if k.val = 2 then (b.1 + TiltedIsing.unitVec b.2, j)
  else if k.val = 3 then (b.1 - TiltedIsing.unitVec j, b.2)
  else if k.val = 4 then (b.1 - TiltedIsing.unitVec j, j)
  else (b.1 - TiltedIsing.unitVec j + TiltedIsing.unitVec b.2, j)

private def planarLocalCandidates (b : Bond) : Finset Bond :=
  Finset.univ.biUnion fun j : Fin 3 =>
    Finset.univ.image (planarLocalCandidate b j)

private theorem planarLocalCandidate_mem (b : Bond) (j : Fin 3) (k : Fin 6) :
    planarLocalCandidate b j k ∈ planarLocalCandidates b := by
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

private theorem planarAdj_mem_localCandidates {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : b' ∈ planarLocalCandidates b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  rcases hb with hb | hb | hb | hb
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'; exact (hne rfl).elim
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c, i) j 0
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c, i) j 1
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c, i) j 2
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c, j) i 0
    · subst b'; exact (hne rfl).elim
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c, j) i 2
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c, j) i 1
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c + TiltedIsing.unitVec j, i) j 3
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c + TiltedIsing.unitVec j, i) j 4
    · subst b'; exact (hne rfl).elim
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate, add_assoc] using
        planarLocalCandidate_mem (c + TiltedIsing.unitVec j, i) j 5
  · subst b
    rcases hb' with hb' | hb' | hb' | hb'
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c + TiltedIsing.unitVec i, j) i 4
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate] using
        planarLocalCandidate_mem (c + TiltedIsing.unitVec i, j) i 3
    · subst b'
      simpa [planarLocalCandidates, planarLocalCandidate, add_comm] using
        planarLocalCandidate_mem (c + TiltedIsing.unitVec i, j) i 5
    · subst b'; exact (hne rfl).elim

private theorem planarPlaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem planarLocalCandidates_card_le (b : Bond) :
    (planarLocalCandidates b).card ≤ 18 := by
  classical
  unfold planarLocalCandidates
  calc
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)),
        (Finset.univ.image (planarLocalCandidate b j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 3)), 6 := by
      apply Finset.sum_le_sum
      intro j hj
      exact (Finset.card_image_le).trans_eq (by simp)
    _ = 18 := by simp

/-- Every planar plaquette has at most 18 neighboring plaquettes. -/
theorem planarPlaquetteNeighbor_card_le (p : Bond) :
    (planarPlaquetteGraph.neighborSet p).Finite ∧
      (planarPlaquetteGraph.neighborSet p).ncard ≤ 18 := by
  let s := planarLocalCandidates p
  have hsub : planarPlaquetteGraph.neighborSet p ⊆ (s : Set Bond) := by
    intro q hq
    change p ≠ q ∧ (TiltedIsing.PlaquetteAdj p q ∨ TiltedIsing.PlaquetteAdj q p) at hq
    rcases hq.2 with hpq | hqp
    · exact planarAdj_mem_localCandidates hpq
    · exact planarAdj_mem_localCandidates (planarPlaquetteAdj_symm hqp)
  refine ⟨s.finite_toSet.subset hsub, ?_⟩
  exact (Set.ncard_le_ncard hsub).trans (by
    simpa only [Set.ncard_coe_finset] using planarLocalCandidates_card_le p)

private theorem planarDiagonalRay_injective (q : Cube) :
    Function.Injective (fun k : ℕ => q + (k : ℤ) • (1, 1, 1)) := by
  intro k l h
  have hfirst := congrArg (fun x : Cube => x.1) h
  simp [Prod.smul_def] at hfirst
  exact_mod_cast hfirst

private theorem planarBoundaryEq_implies_fillingEq_step
    (F G : Cube → Bool) (hB : planarFillingBoundary F = planarFillingBoundary G)
    (q : Cube) (hfar : F (q + (1, 1, 1)) = G (q + (1, 1, 1))) :
    F q = G q := by
  have edgeBack (x : Cube) (i : Fin 3)
      (hD : (x, i) ∈ planarFillingBoundary F ↔ (x, i) ∈ planarFillingBoundary G)
      (hxy : F (x + TiltedIsing.unitVec i) = G (x + TiltedIsing.unitVec i)) :
      F x = G x := by
    change (F x ≠ F (x + TiltedIsing.unitVec i)) ↔
      (G x ≠ G (x + TiltedIsing.unitVec i)) at hD
    cases hFx : F x <;> cases hGx : G x <;>
      cases hFy : F (x + TiltedIsing.unitVec i) <;>
      cases hGy : G (x + TiltedIsing.unitVec i) <;> simp_all
  have hBmem (x : Cube) (i : Fin 3) :
      (x, i) ∈ planarFillingBoundary F ↔ (x, i) ∈ planarFillingBoundary G := by
    rw [hB]
  let q₂ := q + TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1
  let q₁ := q + TiltedIsing.unitVec 0
  have h₂ : F q₂ = G q₂ := by
    apply edgeBack q₂ 2
      (by simpa [q₂, add_assoc] using hBmem q₂ 2)
    · simpa [q₂, add_assoc, TiltedIsing.unitVec] using hfar
  have h₁ : F q₁ = G q₁ := by
    apply edgeBack q₁ 1
      (by simpa [q₁, TiltedIsing.unitVec] using hBmem q₁ 1)
    simpa [q₁, q₂, add_assoc, TiltedIsing.unitVec] using h₂
  apply edgeBack q 0 (by simpa [TiltedIsing.unitVec] using hBmem q 0)
  simpa [q₁, TiltedIsing.unitVec] using h₁

private theorem planarContour_ext_of_filling_eq {γ δ : PlanarContour}
    (h : γ.filling = δ.filling) : γ = δ := by
  cases γ with
  | mk f hf hn hb hc =>
    cases δ with
    | mk g hg hn' hb' hc' =>
      dsimp at h
      subst g
      congr 1

/-- Finite boundary support as a contour-coordinate finset. -/
private def planarContourBoundaryFinset (γ : PlanarContour) : Finset Bond :=
  γ.boundary_finite.toFinset

private theorem mem_planarContourBoundaryFinset (γ : PlanarContour) (p : Bond) :
    p ∈ planarContourBoundaryFinset γ ↔ p ∈ planarFillingBoundary γ.filling := by
  simp [planarContourBoundaryFinset]

/-- A finite zero-end filling is determined by its complete disagreement boundary. -/
theorem planarContour_eq_of_boundary_eq {γ δ : PlanarContour}
    (h : planarFillingBoundary γ.filling = planarFillingBoundary δ.filling) : γ = δ := by
  have hfill : γ.filling = δ.filling := by
    funext x
    let U : Set Cube := {y | γ.filling y = true} ∪ {y | δ.filling y = true}
    have hU : U.Finite := by
      dsimp [U]
      exact γ.filling_finite.union δ.filling_finite
    let ray (k : ℕ) := x + (k : ℤ) • (1, 1, 1)
    have hk : ∃ k : ℕ, ray k ∉ U := by
      by_contra h
      have hall : ∀ k : ℕ, ray k ∈ U := by
        intro k
        by_contra hk
        exact h ⟨k, hk⟩
      have hinf := Set.infinite_of_injective_forall_mem
        (planarDiagonalRay_injective x) hall
      exact hinf.not_finite hU
    obtain ⟨k, hk⟩ := hk
    let y := ray k
    have hyγ : γ.filling y = false := by
      by_contra hh
      have ht : γ.filling y = true := by cases hv : γ.filling y <;> simp_all
      exact hk (Or.inl ht)
    have hyδ : δ.filling y = false := by
      by_contra hh
      have ht : δ.filling y = true := by cases hv : δ.filling y <;> simp_all
      exact hk (Or.inr ht)
    have hback : ∀ n : ℕ, γ.filling (ray n) = δ.filling (ray n) →
        γ.filling x = δ.filling x := by
      intro n
      induction n with
      | zero =>
          intro hk
          have hray0 : ray 0 = x := by simp [ray, Prod.smul_def, Prod.add_def]
          simpa only [hray0] using hk
      | succ n ih =>
          intro hk
          have hs := planarBoundaryEq_implies_fillingEq_step γ.filling δ.filling h
            (ray n) (by simpa [ray, Prod.smul_def, Nat.cast_succ, add_assoc] using hk)
          exact ih hs
    have hxray : γ.filling (ray k) = δ.filling (ray k) := by
      rw [← show y = ray k from rfl, hyγ, hyδ]
    exact hback k hxray
  exact planarContour_ext_of_filling_eq hfill

/-- Number of size-`m` planar contours whose boundary contains a prescribed plaquette. -/
theorem planarRootedContourCount (s : Finset PlanarContour) (p : Bond) (m : ℕ) :
    (s.filter fun γ => p ∈ planarFillingBoundary γ.filling ∧
      planarContourSize γ = m).card ≤ 18 ^ (2 * (m - 1)) := by
  classical
  let t := s.filter fun γ => p ∈ planarFillingBoundary γ.filling ∧
    planarContourSize γ = m
  let target := rootedConnectedVertexSets planarPlaquetteGraph p m
  have hdeg (q : Bond) : (planarPlaquetteGraph.neighborSet q).Finite ∧
      (planarPlaquetteGraph.neighborSet q).ncard ≤ 18 := planarPlaquetteNeighbor_card_le q
  have htarget : target.Finite := by
    letI : SimpleGraph.LocallyFinite planarPlaquetteGraph := fun q => (hdeg q).1.fintype
    exact rootedConnectedVertexSets_finite planarPlaquetteGraph p m
  have hf : ∀ γ ∈ (t : Set PlanarContour),
      planarContourBoundaryFinset γ ∈ target := by
    intro γ hγ
    have h := (Finset.mem_filter.mp hγ).2
    have hfinite : (planarFillingBoundary γ.filling).Finite := γ.boundary_finite
    have hcard : (planarContourBoundaryFinset γ).card = m := by
      rw [planarContourBoundaryFinset, ← Set.ncard_eq_toFinset_card _ hfinite]
      exact h.2
    have hp : p ∈ planarContourBoundaryFinset γ :=
      (mem_planarContourBoundaryFinset γ p).2 h.1
    refine ⟨hcard, hp, ?_⟩
    change (planarPlaquetteGraph.induce
      (planarContourBoundaryFinset γ : Set Bond)).Connected
    have hset : (planarContourBoundaryFinset γ : Set Bond) =
        planarFillingBoundary γ.filling := by
      ext q
      exact mem_planarContourBoundaryFinset γ q
    rw [hset]
    exact γ.boundary_connected
  have hinj : Set.InjOn (fun γ : PlanarContour =>
      planarContourBoundaryFinset γ) (t : Set PlanarContour) := by
    intro γ hγ δ hδ heq
    apply planarContour_eq_of_boundary_eq
    ext p
    change planarContourBoundaryFinset γ = planarContourBoundaryFinset δ at heq
    constructor
    · intro hp
      have hp' : p ∈ planarContourBoundaryFinset γ :=
        (mem_planarContourBoundaryFinset γ p).2 hp
      rw [heq] at hp'
      exact (mem_planarContourBoundaryFinset δ p).1 hp'
    · intro hp
      have hp' : p ∈ planarContourBoundaryFinset δ :=
        (mem_planarContourBoundaryFinset δ p).2 hp
      rw [← heq] at hp'
      exact (mem_planarContourBoundaryFinset γ p).1 hp'
  have hc := Set.ncard_le_ncard_of_injOn
    (fun γ : PlanarContour => planarContourBoundaryFinset γ)
    hf hinj htarget
  have hcount := rootedConnectedSetCount planarPlaquetteGraph 18 hdeg p m
  have hcard : (t : Set PlanarContour).ncard = t.card := by simp
  calc
    t.card = (t : Set PlanarContour).ncard := hcard.symm
    _ ≤ target.ncard := hc
    _ ≤ 18 ^ (2 * (m - 1)) := hcount

/-- Rooted planar contour activities obey the standard animal series estimate. -/
theorem planarRootWeight_sum_le (s : Finset PlanarContour) (p : Bond) (α : ℝ)
    (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ γ ∈ s with p ∈ planarFillingBoundary γ.filling,
      Real.exp (-α * (planarContourSize γ : ℝ))) ≤ 2 * Real.exp (-α) := by
  let t := s.filter fun γ => p ∈ planarFillingBoundary γ.filling
  have hcount (m : ℕ) :
      (t.filter fun γ => planarContourSize γ = m).card ≤ 18 ^ (2 * (m - 1)) := by
    simpa [t, Finset.filter_filter, and_comm] using planarRootedContourCount s p m
  have h := finiteAnimalWeight_sum_le t planarContourSize
    (fun γ hγ => by
      have hfinite := γ.boundary_finite
      have hpos : 0 < planarContourSize γ := by
        dsimp [planarContourSize]
        rw [Set.ncard_eq_toFinset_card _ hfinite]
        exact Finset.card_pos.mpr ⟨γ.boundary_nonempty.choose,
          hfinite.mem_toFinset.mpr γ.boundary_nonempty.choose_spec⟩
      exact Nat.succ_le_iff.mpr hpos)
    hcount α hr
  simpa [t, Finset.sum_filter] using h

end TiltedIsing.Impl.Ising
end

