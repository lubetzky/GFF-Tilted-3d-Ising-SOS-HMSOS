-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarSlices
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryWeights
public import TiltedIsing.Impl.Sos.HistoryScales
public import TiltedIsing.Impl.Lozenge.GeometryPaths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! # Enlarged coefficients of actual finite planar histories in a window

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The indexing histories, physical
footprints, incidence slices, energies and tiling closures are planar.
The window `S` is a localization of the history carrier, not a finite
energy cutoff. Comparing this windowed sum with the unrestricted planar
coefficient still requires uniform confinement of all its summands.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

namespace SosLocalPlanarHistory
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {S : Set Cube}

/-- Project an oriented reference face onto its actual planar lozenge. -/
def faceTile (q : OrientedReferenceFace) : HexVertex × HexVertex :=
  plaquetteEdge q.1.1 q.1.2

/-- The finite planar lozenge footprint of a base history component. -/
def componentTiles (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (C : h.overlapGraph.ConnectedComponent) : Finset (HexVertex × HexVertex) :=
  (h.componentFootprint_finite hS C).toFinset.image faceTile

/-- The actual planar lozenges of one normal-and-slot slice. -/
def sliceTiles (h : SosLocalPlanarHistory φ S) (hS : S.Finite) (d : h.Defect)
    (p : Square × Fin 3) : Finset (HexVertex × HexVertex) :=
  (h.sliceFaces_finite hS d p.1 p.2).toFinset.image faceTile

/-- The source's isolated-defect excess, summed over all physical bonds
with their direction label. Inner defects use the actual intermediate
reference (§3.2.3 [`sec:sos-positive-expansion`]). -/
def defectExcess (h : SosLocalPlanarHistory φ S) : h.Defect → ℝ
  | .inl a => (∑' b : Bond, sosLocalityBondWeight a.1.1.1 φ.1 b : ℤ)
  | .inr g => (∑' b : Bond, sosLocalityBondWeight g.1.1.1 h.intermediate.1 b : ℤ)

/-- Allocate excess to a base component by its actual defect members,
as required, rather than by a chosen ambient history. -/
def componentExcess (h : SosLocalPlanarHistory φ S)
    (C : h.overlapGraph.ConnectedComponent) : ℝ :=
  ∑ d : h.Defect, if d ∈ C.supp then h.defectExcess d else 0

/-- Component allocation counts every isolated-defect excess once. This is
the finite partition step in the planar energy identification, distinct
from the physical additivity of patch insertion (§3.2.3 [`sec:sos-positive-expansion`]). -/
theorem sum_componentExcess (h : SosLocalPlanarHistory φ S) :
    (∑ C : h.overlapGraph.ConnectedComponent, h.componentExcess C) =
      ∑ d : h.Defect, h.defectExcess d := by
  unfold componentExcess
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

/-- Planar long incidence slices. At the source regime `L > 1`, dots
are excluded by their cardinality and retained wall slices are precisely
the long rows (the proof of Proposition 3.6 [`prop:stack-witness`]; §3.2.5 [`sec:sos-mixed-coefficients`]). -/
def retainedSlice (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ)
    (d : h.Defect) (p : Square × Fin 3) : Prop :=
  d ∈ C.supp ∧ p ∈ h.sliceSlots d ∧ L ≤ ((h.sliceTiles hS d p).card : ℝ)

/-- The tiles covered by retained planar slices. Repeated slice
representations have no effect on this union. -/
def retainedSliceTiles (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (C : h.overlapGraph.ConnectedComponent) (L : ℝ) : Set (HexVertex × HexVertex) :=
  ⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice hS C L d p), (h.sliceTiles hS d p : Set _)

/-- The actual planar tube around one incidence slice, computed by
positive-area tiling closure of its union of open radius-`R` balls. -/
def sliceTube (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (d : h.Defect) (p : Square × Fin 3) (R : ℝ) : Set (HexVertex × HexVertex) :=
  tilingClosure (surfacePlaquetteImage φ.1)
    (triangularBallUnion (lozengeCenter '' (h.sliceTiles hS d p : Set _)) R)

/-- The planar deterministic enlargement: all retained tubes and exactly
the uncovered remainder of the component footprint (the proof of Proposition 3.6 [`prop:stack-witness`]). -/
def sliceEnlargement (h : SosLocalPlanarHistory φ S) (hS : S.Finite)
    (C : h.overlapGraph.ConnectedComponent) (L R : ℝ) : Set (HexVertex × HexVertex) :=
  (⋃ d, ⋃ p, ⋃ (_ : h.retainedSlice hS C L d p), h.sliceTube hS d p R) ∪
    ((h.componentTiles hS C : Set _) \ h.retainedSliceTiles hS C L)

/-- The planar source high/low choice of `Q(C)` (§3.2.5 [`sec:sos-mixed-coefficients`]). -/
def selectedPattern (h : SosLocalPlanarHistory φ S) (hS : S.Finite) (β : ℝ)
    (C : h.overlapGraph.ConnectedComponent) : Set (HexVertex × HexVertex) :=
  if ((h.componentTiles hS C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C then
    (h.componentTiles hS C : Set _)
  else h.sliceEnlargement hS C (historyLength β) (historyRadius β)

/-- Join base components whose actual selected planar patterns overlap. -/
def enlargedGraph (h : SosLocalPlanarHistory φ S) (hS : S.Finite) (β : ℝ) :
    SimpleGraph h.overlapGraph.ConnectedComponent where
  Adj C D := C ≠ D ∧ (h.selectedPattern hS β C ∩ h.selectedPattern hS β D).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Exact connected-union test for a planar coefficient summand. -/
def summandIncluded (h : SosLocalPlanarHistory φ S) (hS : S.Finite) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : Prop :=
  Nonempty h.overlapGraph.ConnectedComponent ∧ (h.enlargedGraph hS β).Connected ∧
    (⋃ C, h.selectedPattern hS β C) = (P : Set _)

/-- The high-excess footprint mass used for the planar thin/fat split. -/
def highExcessMass (h : SosLocalPlanarHistory φ S) (hS : S.Finite) (β : ℝ) : ℝ :=
  ∑ C : h.overlapGraph.ConnectedComponent,
    if ((h.componentTiles hS C).card : ℝ) / Real.sqrt β ≤ h.componentExcess C then
      (h.componentTiles hS C).card else 0

/-- The planar summand's source thin test (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def summandThin (h : SosLocalPlanarHistory φ S) (hS : S.Finite) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) : Prop :=
  historyThinThreshold β * P.card ≤ h.highExcessMass hS β

end SosLocalPlanarHistory

variable {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S : Set Cube) (hS : S.Finite)

/-- Full enlarged coefficient on the actual finite planar history window.
There is one summand per unordered two-step family, with the exact
connected-union test and the physical two-stage Boltzmann weight. -/
def sosPlanarWindowCoefficient (β : ℝ) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' h : SosLocalPlanarHistory φ S,
    if h.summandIncluded hS β P then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- Thin part of the same actual planar windowed coefficient. -/
def sosPlanarWindowThinCoefficient (β : ℝ) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' h : SosLocalPlanarHistory φ S,
    if h.summandIncluded hS β P ∧ h.summandThin hS β P then
      ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- Fat part, with precisely the complementary planar summand test. -/
def sosPlanarWindowFatCoefficient (β : ℝ) (P : Finset (HexVertex × HexVertex)) : ENNReal :=
  ∑' h : SosLocalPlanarHistory φ S,
    if h.summandIncluded hS β P ∧ ¬ h.summandThin hS β P then
      ENNReal.ofReal (Real.exp (-β * h.excess)) else 0

/-- The planar parts partition the same history series, also when it is
infinite. No summability or energy cutoff is inserted into the carrier. -/
theorem sosPlanarWindowCoefficient_eq_thin_add_fat (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) :
    sosPlanarWindowCoefficient φ S hS β P = sosPlanarWindowThinCoefficient φ S hS β P +
      sosPlanarWindowFatCoefficient φ S hS β P := by
  unfold sosPlanarWindowCoefficient sosPlanarWindowThinCoefficient sosPlanarWindowFatCoefficient
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro h
  by_cases hi : h.summandIncluded hS β P <;>
    by_cases ht : h.summandThin hS β P <;> simp [hi, ht]

end
end TiltedIsing.Impl.Sos
end
