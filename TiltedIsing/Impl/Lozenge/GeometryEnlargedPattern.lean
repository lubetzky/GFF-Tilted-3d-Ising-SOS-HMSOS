-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintApplication
public import TiltedIsing.Impl.Sos.HistoryScales

/-!
# Enlarged patterns and their overlap graph

The definition of `Qφ(D)` and the shared-lozenge overlap convention are
those of §3.1.4 [`sec:hmsos-rg-input`]. The reference is the monotone-surface plaquette matching, with the sorting coordinate relabeling
used by `hmsosFootprint`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section

/-- A planar monotone reference with the coordinate ends required for its
full-plane lozenge tiling (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). No new tile
carrier is introduced: the matching remains `surfacePlaquetteImage spin`. -/
structure PlanarFootprintReference where
  spin : Cube → Bool
  monotone : Monotone3 spin
  ends : ∀ i : Fin 3, HasFiberEnds i spin

/-- The diagonal matching of the reference. -/
def PlanarFootprintReference.tiling (φ : PlanarFootprintReference) :
    Set (HexVertex × HexVertex) := surfacePlaquetteImage φ.spin

theorem PlanarFootprintReference.isPerfectMatching (φ : PlanarFootprintReference) :
    IsPerfectHoneycombMatching φ.tiling :=
  (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2

/-- The source good/bad choice at fixed scales, §3.1.4 [`sec:hmsos-rg-input`]. This
definition is meaningful for every support and every admissible radius. -/
def enlargedPatternAtScales (φ : PlanarFootprintReference) (B L R : ℝ) (hR : 2 ≤ R)
    (D : Finset Square) : Finset (HexVertex × HexVertex) :=
  if ((footprintStackPattern φ.spin D).card : ℝ) < B * D.card then
    footprintStackPattern φ.spin D
  else footprintStackWitness φ.spin φ.monotone φ.ends D L R hR

/-- §3.1.4 [`sec:hmsos-rg-input`]: `Qφ(D)` at the history scales, §3.1.4 [`sec:hmsos-rg-input`].
The radius premise is part of the scale regime of `historyScales`, rather
than a footprint or witness estimate assumed as input. -/
def enlargedPattern (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : Finset Square) : Finset (HexVertex × HexVertex) :=
  enlargedPatternAtScales φ (historyBudget β) (historyLength β) (historyRadius β) hR D

theorem enlargedPatternAtScales_good (φ : PlanarFootprintReference) (B L R : ℝ)
    (hR : 2 ≤ R) (D : Finset Square)
    (hg : ((footprintPlaquettes φ.spin (nbhd2 (D : Set Square))).ncard : ℝ) < B * D.card) :
    enlargedPatternAtScales φ B L R hR D = footprintStackPattern φ.spin D := by
  unfold enlargedPatternAtScales
  rw [footprintStackPattern_card φ.spin φ.monotone φ.ends D]
  exact if_pos hg

theorem enlargedPatternAtScales_bad (φ : PlanarFootprintReference) (B L R : ℝ)
    (hR : 2 ≤ R) (D : Finset Square)
    (hb : B * D.card ≤ (footprintPlaquettes φ.spin (nbhd2 (D : Set Square))).ncard) :
    enlargedPatternAtScales φ B L R hR D =
      footprintStackWitness φ.spin φ.monotone φ.ends D L R hR := by
  unfold enlargedPatternAtScales
  rw [footprintStackPattern_card φ.spin φ.monotone φ.ends D]
  exact if_neg (not_lt.mpr hb)

theorem footprintStackPattern_subset_enlargedPatternAtScales
    (φ : PlanarFootprintReference) (B L R : ℝ) (hR : 2 ≤ R) (D : Finset Square) :
    footprintStackPattern φ.spin D ⊆ enlargedPatternAtScales φ B L R hR D := by
  unfold enlargedPatternAtScales
  split
  · exact Finset.Subset.refl _
  · intro e he
    rw [← Finset.mem_coe, footprintStackWitness_coe]
    exact subset_stackEnlargement φ.tiling (footprintStackPattern φ.spin D)
      (footprintStackPieces φ.spin D) L hR
      (footprintStackPattern_in_tiling φ.spin φ.monotone φ.ends D)
      (footprintStackPieces_cover φ.spin D) he

theorem enlargedPatternAtScales_subset_tiling (φ : PlanarFootprintReference)
    (B L R : ℝ) (hR : 2 ≤ R) (D : Finset Square) :
    (enlargedPatternAtScales φ B L R hR D : Set _) ⊆ φ.tiling := by
  unfold enlargedPatternAtScales
  split
  · exact footprintStackPattern_in_tiling φ.spin φ.monotone φ.ends D
  · rw [footprintStackWitness_coe]
    exact (stackEnlargement_finite_subset φ.tiling φ.isPerfectMatching
      (footprintStackPattern φ.spin D) (footprintStackPieces φ.spin D) L hR
      (footprintStackPattern_in_tiling φ.spin φ.monotone φ.ends D)).2

/-- Defects are joined exactly when their enlarged patterns share a lozenge,
§3.1.4 [`sec:hmsos-rg-input`]. Adjacency along a tile boundary is deliberately allowed
between different components of this graph. -/
def enlargedPatternOverlapGraph (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) : SimpleGraph (Finset Square) where
  Adj D E := D ≠ E ∧ ¬ Disjoint (enlargedPattern φ β hR D) (enlargedPattern φ β hR E)
  symm := ⟨by intro D E h; exact ⟨h.1.symm, fun hdis => h.2 hdis.symm⟩⟩
  loopless := ⟨by intro D h; exact h.1 rfl⟩

theorem enlargedPatternOverlapGraph_adj_iff (φ : PlanarFootprintReference) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (D E : Finset Square) :
    (enlargedPatternOverlapGraph φ β hR).Adj D E ↔
      D ≠ E ∧ ∃ e ∈ enlargedPattern φ β hR D, e ∈ enlargedPattern φ β hR E := by
  simp [enlargedPatternOverlapGraph, Finset.not_disjoint_iff]

end
end TiltedIsing.Impl.Lozenge

/-!
## §3.1.4 [`sec:hmsos-rg-input`]

```lean
def enlargedPattern (φ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : Finset Square) : Finset (HexVertex × HexVertex) :=
  enlargedPatternAtScales φ (historyBudget β) (historyLength β) (historyRadius β) hR D
```

* Fixed reference: `φ : PlanarFootprintReference`, the monotone spin surface and its coordinate ends.
* History-scale parameters: `β`, `historyBudget β`, `historyLength β`, `historyRadius β`; `hR` is the radius regime guaranteed by `historyScales`.
* Each support: `D : Finset Square`.
* Good clause: `enlargedPatternAtScales` returns `footprintStackPattern` when its cardinality is `< B * D.card`; `enlargedPatternAtScales_good` identifies this test with the plaquette count.
* Bad clause: the same definition returns `footprintStackWitness`; `enlargedPatternAtScales_bad` gives the `≥` case including equality.
* Contains the reference footprint: `footprintStackPattern_subset_enlargedPatternAtScales`.
* Deterministic long-stack tubes plus removed pieces: `footprintStackWitness_coe` identifies the witness with the existing `stackEnlargement`, without a new geometric choice.
* Overlap joins exactly defects with a shared lozenge: `enlargedPatternOverlapGraph` and `enlargedPatternOverlapGraph_adj_iff`; boundary adjacency of tiles is not an overlap edge.
-/

/-!
Verification: `#print axioms TiltedIsing.Impl.Lozenge.enlargedPattern`
returned `[propext, Classical.choice, Quot.sound]`.
-/
