-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchGram
import TiltedIsing.Impl.RG.TorusFirstTreesOccurrencePatchIdentification
import Mathlib.Tactic

/-! # Original torus supports of selected patch cumulants -/

public section
namespace TiltedIsing.Impl.RG

open Classical Lozenge Dimers
open scoped ENNReal

/-- The reflected planar patch support maps injectively onto the
original connected quotient support. This applies across all patches
of one input, since the cut-open chart enumerates the matched endpoints. -/
theorem torusFirstTrees_physicalPatchSupport
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T)
    {n t : ℕ} (S : SelectedPatchSupport n t)
    (hB : Set.range S.black =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord))
    (hW : Set.range S.white =
      ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord)) :
    let π := quotientHex (rgPeriodLattice T.basis) ∘ firstTreePatchVertexEquiv.symm
    (firstTreePatchSupport S).image π = rgTorusPatternSupport P ∧
      Set.InjOn π (firstTreePatchSupport S : Set HexVertex) := by
  classical
  intro π
  let Γ := rgPeriodLattice T.basis
  let B (i : Fin n) : HexVertex := (selectedPatchFourierCoord (-S.black i), true)
  let W := firstTreePatchWhitePosition S
  have hπB (i : Fin n) : π (B i) = quotientHex Γ (blackVertex (S.black i)) := by
    simp [π, Γ, B, firstTreePatchVertexEquiv, selectedPatchFourierCoord, blackVertex]
  have hπW (i : Fin n) : π (W i) = quotientHex Γ (whiteVertex (S.white i)) := by
    simp [π, Γ, W, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
      selectedPatchFourierCoord, whiteVertex]
  have hB' : Set.range S.black = Set.range (torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P) :=
    hB.trans (torusFirstTrees_cutOpenBlackOccurrence_range T a b P).symm
  have hW' : Set.range S.white = Set.range (torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P) :=
    hW.trans (torusFirstTrees_cutOpenWhiteOccurrence_range T a b P).symm
  have hprojB : Set.range (π ∘ B) = Set.range (fun i => (rgTorusPatternBlackAt P i).val) := by
    calc
      _ = (fun x => quotientHex Γ (blackVertex x)) '' Set.range S.black := by
        simp only [← Set.range_comp, Function.comp_def, hπB]
      _ = _ := by
        rw [hB', ← Set.range_comp]
        simp only [Γ, Function.comp_def, torusFirstTrees_cutOpenBlackOccurrence_quotient]
  have hprojW : Set.range (π ∘ W) = Set.range (fun i => (rgTorusPatternWhiteAt P i).val) := by
    calc
      _ = (fun x => quotientHex Γ (whiteVertex x)) '' Set.range S.white := by
        simp only [← Set.range_comp, Function.comp_def, hπW]
      _ = _ := by
        rw [hW', ← Set.range_comp]
        simp only [Γ, Function.comp_def, torusFirstTrees_cutOpenWhiteOccurrence_quotient]
  constructor
  · ext x
    have hBmem : x ∈ (Finset.univ.image B).image π ↔ x ∈ Set.range (π ∘ B) := by
      simp [Finset.image_image, eq_comm]
    have hWmem : x ∈ (Finset.univ.image W).image π ↔ x ∈ Set.range (π ∘ W) := by
      simp [Finset.image_image, eq_comm]
    change x ∈ (Finset.univ.image B ∪ Finset.univ.image W).image π ↔ _
    rw [Finset.image_union, Finset.mem_union, hBmem, hWmem, hprojB, hprojW]
    simp only [rgTorusPatternSupport, rgTorusEdgeFamilySupport, Finset.mem_biUnion,
      rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton, Set.mem_range]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨((rgTorusPatternIndexEquiv P).symm i).val,
          ((rgTorusPatternIndexEquiv P).symm i).property, Or.inl rfl⟩
      · exact ⟨((rgTorusPatternIndexEquiv P).symm i).val,
          ((rgTorusPatternIndexEquiv P).symm i).property, Or.inr rfl⟩
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl ⟨rgTorusPatternIndexEquiv P ⟨e, he⟩, by
          simp [rgTorusPatternBlackAt]⟩
      · exact Or.inr ⟨rgTorusPatternIndexEquiv P ⟨e, he⟩, by
          simp [rgTorusPatternWhiteAt]⟩
  · have hBinj : Function.Injective (π ∘ B) := by
      simpa only [Function.comp_def, hπB] using
        torusEntropyPatches_cutOpenBlackRange_projection_injective T a b P S.black S.black_injective hB
    have hWinj : Function.Injective (π ∘ W) := by
      simpa only [Function.comp_def, hπW] using
        torusEntropyPatches_cutOpenWhiteRange_projection_injective T a b P S.white S.white_injective hW
    intro x hx z hz he
    change x ∈ Finset.univ.image B ∪ Finset.univ.image W at hx
    change z ∈ Finset.univ.image B ∪ Finset.univ.image W at hz
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx hz
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hz with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact congrArg B (hBinj he)
    · rw [hπB, hπW] at he
      simpa [quotientHex, blackVertex, whiteVertex] using congrArg Prod.snd he
    · rw [hπW, hπB] at he
      simpa [quotientHex, blackVertex, whiteVertex] using congrArg Prod.snd he
    · exact congrArg W (hWinj he)

/-- The row and column centres in the selected-site estimate are the
same positions used by the physical contraction stencil. -/
theorem torusFirstTrees_physicalPatch_stencil
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (T : RGTorusShape) (D : FirstIntegrationCutoff) (a b : V → ℝ) (P : V → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1) (s : ℝ)
    (x z : FirstTreePatchLabel n) (hx : x.2 = true) (hz : z.2 = false) :
    let Γ := rgPeriodLattice T.basis
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)
    let u := torusFirstTreesSelectedSite Γ S x
    let v := torusFirstTreesSelectedSite Γ S z
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance ST D y)
      ((firstTreePatchEnum n).symm x.1) ((firstTreePatchEnum n).symm z.1)‖ *
        Real.exp (s * torusFirstTreesQuotientEdgeCost Γ u.1 v.1)) ≤
      torusFirstTreesStencilEdge Γ s (torusFirstStepActualFastPhysicalValue D y) u v := by
  intro Γ ST K u v
  have hu : u = ((ST x.1.1).white x.1.2).val := by
    dsimp only [u, torusFirstTreesSelectedSite, firstTreePatchLabelPosition]
    rw [if_pos hx]
    simp [Γ, firstTreePatchWhitePosition, firstTreePatchVertexEquiv,
      selectedPatchFourierCoord, whiteVertex, ST, torusEntropyPatches_quotientPatchSupport]
  have hv : v = torusFirstTreesFatColumnSite (ST z.1.1) z.1.2 := by
    dsimp only [v, torusFirstTreesSelectedSite, firstTreePatchLabelPosition,
      torusFirstTreesFatColumnSite]
    rw [if_neg (by simpa [hz])]
    have hp : (ST z.1.1).patch z.1.2 = (S z.1.1).patch z.1.2 := rfl
    rw [hp]
    by_cases h : (S z.1.1).patch z.1.2 = none
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchVertexEquiv,
        selectedPatchFourierCoord, blackVertex, ST, torusEntropyPatches_quotientPatchSupport]
    · simp [h, Γ, firstTreePatchBlackPosition, firstTreePatchWhitePosition,
        firstTreePatchVertexEquiv, selectedPatchFourierCoord, whiteVertex, ST,
        torusEntropyPatches_quotientPatchSupport]
  rw [hu, hv]
  exact torusFirstTrees_actualSelectedCovariance_le_stencil ST D.weights y hy D s x.1 z.1

/-- With no selected patches, each cut-open occurrence retains its
original endpoint. This is the chart for thin inputs and free-source
edge inputs in the same comparison as the fat charts. -/
@[expose] noncomputable def torusFirstTreesOrdinarySelectedSupport
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    SelectedPatchSupport (Fintype.card (RGTorusPatternEdgeIndex P)) 0 where
  black := torusFirstTreesCutOpenBlackOccurrenceCoordinate T a b P
  white := torusFirstTreesCutOpenWhiteOccurrenceCoordinate T a b P
  black_injective := by
    intro i j h
    let ST := rgTorusPatternPatchSupport P 0 (fun _ => none)
    apply ST.black_injective
    apply Subtype.ext
    rw [show (ST.black i).val = (rgTorusPatternBlackAt P i).val from rfl,
      show (ST.black j).val = (rgTorusPatternBlackAt P j).val from rfl,
      ← torusFirstTrees_cutOpenBlackOccurrence_quotient T a b P i,
      ← torusFirstTrees_cutOpenBlackOccurrence_quotient T a b P j, h]
  white_injective := by
    intro i j h
    let ST := rgTorusPatternPatchSupport P 0 (fun _ => none)
    apply ST.white_injective
    apply Subtype.ext
    rw [show (ST.white i).val = (rgTorusPatternWhiteAt P i).val from rfl,
      show (ST.white j).val = (rgTorusPatternWhiteAt P j).val from rfl,
      ← torusFirstTrees_cutOpenWhiteOccurrence_quotient T a b P i,
      ← torusFirstTrees_cutOpenWhiteOccurrence_quotient T a b P j, h]
  patch := fun _ => none

/-- The ordinary chart satisfies both cut-open endpoint range identities. -/
theorem torusFirstTrees_ordinarySelectedSupport_ranges
    (T : RGTorusShape) (a b : ℝ) (P : RGTorusPattern T) :
    let S := torusFirstTreesOrdinarySelectedSupport T a b P
    Set.range S.black = ((torusEntropyPatches_cutOpenSelectedPattern T a b P).black : Set HexCoord) ∧
    Set.range S.white = ((torusEntropyPatches_cutOpenSelectedPattern T a b P).white : Set HexCoord) :=
  ⟨torusFirstTrees_cutOpenBlackOccurrence_range T a b P,
    torusFirstTrees_cutOpenWhiteOccurrence_range T a b P⟩

end TiltedIsing.Impl.RG
