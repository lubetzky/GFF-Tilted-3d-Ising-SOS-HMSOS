-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumPlanarDensity
import Mathlib.Tactic

/-! # Input-cell fibres of the empty exterior coefficient -/

public section

open Classical

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- An embedded planar vacuum tuple rooted at one of its input cells.
Projection is injective on the entire cell footprint. -/
@[expose] def WitnessFirstStepEmbeddedVacuumTuple (T : RGTorusShape) (x : HexCoord) :=
  {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
    x ∈ witnessFirstStepPlanarVacuumCells i ∧
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (witnessFirstStepPlanarVacuumCells i : Set HexCoord)}

/-- Full cell injectivity implies the vertex injectivity needed for
each original planar pattern to descend. -/
theorem witnessFirstStepEmbeddedVacuumTuple_injOn (T : RGTorusShape) (x : HexCoord)
    (i : WitnessFirstStepEmbeddedVacuumTuple T x) (j : Fin (i.val.1 + 1)) :
    Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (i.val.2 j).1 : Set HexVertex) := by
  intro v hv w hw he
  have hmem {u : HexVertex} (hu : u ∈ rgPlanarPatternSupportFinset (i.val.2 j).1) :
      u.1 ∈ witnessFirstStepPlanarVacuumCells i.val :=
    Finset.mem_image.mpr ⟨u, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩, rfl⟩
  exact Prod.ext (i.property.2 (hmem hv) (hmem hw) (congrArg Prod.fst he))
    (congrArg (fun q : QuotientHexVertex (rgPeriodLattice T.basis) => q.2) he)

/-- Projection of an embedded vacuum tuple, keeping the input-cell
root and the order of the original repeated inputs. -/
@[expose] noncomputable def witnessFirstStepEmbeddedVacuumTuple_project
    (T : RGTorusShape) (x : HexCoord) (i : WitnessFirstStepEmbeddedVacuumTuple T x) :
    {p : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) //
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈ witnessFirstStepVacuumCells p} :=
  ⟨torusFirstStepCanonicalTupleProject T i.val (witnessFirstStepEmbeddedVacuumTuple_injOn T x i),
    by
      rw [witnessFirstStepVacuumCells_project]
      exact Finset.mem_image.mpr ⟨x, i.property.1, rfl⟩⟩

/-- Large-input exceptional terms are identified by the same threshold
on an embedded planar tuple and its rooted torus image. -/
theorem witnessFirstStepEmbeddedVacuumTuple_large_iff (T : RGTorusShape) (a : ℝ)
    (x : HexCoord) (i : WitnessFirstStepEmbeddedVacuumTuple T x) :
    torusFirstStepImageTorusLarge T a (witnessFirstStepEmbeddedVacuumTuple_project T x i).val ↔
      ∃ j, a * (T.scale : ℝ) ≤ (rgPlanarPatternSize (i.val.2 j).1 : ℝ) := by
  constructor
  · rintro ⟨j, P, hj, hP⟩
    change Sum.inl (torusFirstTrees_projectPlanarPattern T (i.val.2 j).1
      (witnessFirstStepEmbeddedVacuumTuple_injOn T x i j)) = Sum.inl P at hj
    rw [← Sum.inl.inj hj, torusFirstStep_projectPlanarPattern_size] at hP
    exact ⟨j, hP⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, _, rfl, ?_⟩
    rwa [torusFirstStep_projectPlanarPattern_size]

/-- The embedded part of the signed bulk vacuum density reindexes by
rooted torus inputs. Each term of the inner sum keeps its original
planar tuple and thin/fat labels. The identity works for the small-input
subseries by restriction to the cut in
`witnessFirstStepEmbeddedVacuumTuple_large_iff` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepPlanarVacuum_eq_tsum_rootedFibres_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (T : RGTorusShape) (x : HexCoord)
    (hs : Summable (witnessFirstStepPlanarVacuumRootTerm Q D L M sites x)) :
    (∑' i : WitnessFirstStepEmbeddedVacuumTuple T x,
      witnessFirstStepPlanarVacuumRootTerm Q D L M sites x i.val) =
      ∑' p : {p : FirstTreeInputTupleIndex
          (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) //
            QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈ witnessFirstStepVacuumCells p},
        ∑' i : {i : WitnessFirstStepEmbeddedVacuumTuple T x //
            witnessFirstStepEmbeddedVacuumTuple_project T x i = p},
          witnessFirstStepPlanarVacuumRootTerm Q D L M sites x i.val.val := by
  let E := Equiv.sigmaFiberEquiv (witnessFirstStepEmbeddedVacuumTuple_project T x)
  let f (i : WitnessFirstStepEmbeddedVacuumTuple T x) :=
    witnessFirstStepPlanarVacuumRootTerm Q D L M sites x i.val
  have hsub : Summable f := hs.comp_injective Subtype.val_injective
  have hsig := E.summable_iff.mpr hsub
  exact (E.tsum_eq f).symm.trans hsig.tsum_sigma

end TiltedIsing.Impl.Transfer
