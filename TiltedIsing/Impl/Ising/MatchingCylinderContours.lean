-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingCylinderPlaquettes
public import TiltedIsing.Impl.Ising.ContourSeriesBounds
import Mathlib.Tactic

/-! # Zero-end contours on the infinite matching cylinder

Finite connected plaquette supports with a binary zero-end potential,
the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. No height cutoff is part of the carrier.
The height parameter is the descended diagonal functional of the sector.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Combinatorics
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A binary potential vanishes at both ends and has precisely the specified
plaquette support (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def IsZeroEndFilling {L : AddSubgroup Cube} (height : CubeClass L → ℝ)
    (S : Finset (Plaquette L)) (τ : CubeClass L → Bool) : Prop :=
  (∃ H : ℝ, ∀ v, H < |height v| → τ v = false) ∧
    ∀ b : Bond, (τ (QuotientAddGroup.mk b.1) ≠
      τ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2))) ↔ project L b ∈ S

/-- Finite nonempty edge-connected closed contour supports with zero-end
potential on the infinite cylinder (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def IsContour {L : AddSubgroup Cube} (height : CubeClass L → ℝ)
    (S : Finset (Plaquette L)) : Prop :=
  S.Nonempty ∧ ((graph L).induce (S : Set (Plaquette L))).Connected ∧
    ∃ τ, IsZeroEndFilling height S τ

/-- Contours are supports, not supports equipped with a choice of potential;
this removes multiplicities in the animal count (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
abbrev Contour (L : AddSubgroup Cube) (height : CubeClass L → ℝ) :=
  {S : Finset (Plaquette L) // IsContour height S}

/-- Contour mass counts quotient plaquettes (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def mass {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (γ : Contour L height) : ℕ := γ.val.card

/-- The zero-end potential chosen for a contour (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def filling {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (γ : Contour L height) : CubeClass L → Bool := γ.property.2.2.choose

/-- The chosen potential has the prescribed support and zero ends. -/
theorem filling_spec {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (γ : Contour L height) : IsZeroEndFilling height γ.val (filling γ) :=
  γ.property.2.2.choose_spec

/-- Boltzmann contour activity (§6.6.1 [`sec:ising-bubbles`]). -/
def activity {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (β : ℝ) (γ : Contour L height) : ℝ := Real.exp (-β * (mass γ : ℝ))

/-- Overlap or a shared edge makes two contour types incompatible
(§6.6.1 [`sec:ising-bubbles`]). -/
def Incompatible {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (γ δ : Contour L height) : Prop :=
  ∃ p ∈ γ.val, ∃ q ∈ δ.val, p = q ∨ (graph L).Adj p q

/-- Every contour has positive integer mass. -/
theorem mass_pos {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (γ : Contour L height) : 1 ≤ mass γ :=
  Finset.card_pos.mpr γ.property.1

/-- Rooted counts for arbitrary finite subfamilies of infinite-cylinder contours. -/
theorem rootedCount {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (s : Finset (Contour L height)) (q : Plaquette L) (m : ℕ) :
    (s.filter fun γ => q ∈ γ.val ∧ mass γ = m).card ≤ 18 ^ (2 * (m - 1)) := by
  let t := s.filter fun γ => q ∈ γ.val ∧ mass γ = m
  let target := rootedConnectedVertexSets (graph L) q m
  haveI : SimpleGraph.LocallyFinite (graph L) := fun p =>
    (neighborSet_finite_card_le L p).1.fintype
  have hf : target.Finite := rootedConnectedVertexSets_finite (graph L) q m
  have hmap : ∀ γ ∈ (t : Set (Contour L height)), γ.val ∈ target := by
    intro γ hγ
    have h := (Finset.mem_filter.mp hγ).2
    exact ⟨h.2, h.1, γ.property.2.1⟩
  have hc := Set.ncard_le_ncard_of_injOn
    (fun γ : Contour L height => γ.val) hmap
    (fun _ _ _ _ h => Subtype.ext h) hf
  have hb := MatchingCylinder.rootedConnectedSetCount L q m
  exact (by simpa only [Set.ncard_coe_finset] using hc : t.card ≤ target.ncard).trans hb

/-- Every finite rooted subfamily has uniformly bounded exponential weight. -/
theorem rootWeight_sum_le {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (s : Finset (Contour L height)) (q : Plaquette L) (α : ℝ)
    (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ γ ∈ s with q ∈ γ.val, Real.exp (-α * (mass γ : ℝ))) ≤
      2 * Real.exp (-α) := by
  apply finiteAnimalWeight_sum_le _ mass (fun γ _ => mass_pos γ) _ α hr
  intro m
  simpa only [Finset.filter_filter] using rootedCount s q m

end
end TiltedIsing.Impl.Ising.MatchingCylinder
end
