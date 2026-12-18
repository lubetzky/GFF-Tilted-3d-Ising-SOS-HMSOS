-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalPatchSupport
public import TiltedIsing.Impl.RG.TorusFirstStepSignedColourSwap
import Mathlib.Tactic

/-! # Physical marked connected coefficients and the support-tree series -/

public section
open Classical
open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.RG

open Lozenge Dimers Grassmann

/-- The source-input rooted comparison for the actual physical quotient
cumulant. Only the external leg costs and nonzero selected determinants
are supplied by the input budgets. The fast contractions, original
supports, and Gram factors are evaluated on the actual torus. -/
theorem torusFirstTrees_physicalCumulant_sourceInput_le_of_budgets
    {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : Fin (r+1) → ℝ)
    (P : Fin (r+1) → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s : ℝ) (hs : 0 ≤ s)
    (coef : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (output : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (ext : FirstTreePatchLabel n → ℝ) (hext : ∀ j, 0 ≤ ext j)
    (Cg u : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let support v := rgTorusPatternSupport (P v)
    let g := torusFirstStepActualFastPhysicalValue D.cutoff y
    let C := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    (∀ x, (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ *
      Real.exp (2*s*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S x).1 (output j).1)) ≤ ext x) →
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γm τ Cg u W B →
    let cost (x : FirstTreePatchLabel n) := ext x +
      if x.2 then max 1 ‖W (torusFirstStepModeCoordinates (-(S x.1.1).white x.1.2))‖
      else max 1 ‖B (firstNodePatchForm (S x.1.1) D.cutoff.weights x.1.2)‖
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (
      ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
          Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image output)))) ≤
        ENNReal.ofReal (∏ v, ‖coef v / (K v).det‖) *
          (ENNReal.ofReal ((∏ j, cost (label j)) * Real.exp (2*s*(3*∑ i, ((support i).card : ℝ)))) *
          ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (fun x z => 2*torusFirstTreesStencilEdge Γ (2*s) g x z)
              (support (firstTreeLabelledParent F j)) (support j.succ)) := by
  intro Γ Γm τ ST K support g C label hdet hleg W B hrep cost
  obtain ⟨A, E, hAE, hA, hE⟩ :=
    torusFirstTrees_actualSelectedCovariance_gram T D a b P S hB hW hcharts y hy0 hy1 hy2 Cg u W B hrep
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy0]
    · exact hy1
    · exact hy2
  have hsupport v := torusFirstTrees_physicalPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
  let k := torusFirstTreesStencilEdge Γ (2*s) g
  have h := torusFirstTrees_selectedCumulant_sourceInput_le_of_budgets
    Γ S support (fun v => (hsupport v).1) (fun v => (hsupport v).2) (fun v => (P v).2.2.2)
    K C coef e hdet (fun x => A x.1) (fun x => E x.1) k (torusFirstTrees_stencilEdge_comm Γ _ g)
    output marks hmarks s hs ext hext (fun x z _ _ => hAE x.1 z.1)
    (fun x z hx hz => torusFirstTrees_physicalPatch_stencil T D.cutoff a b P S hB hW y hy (2*s) x z hx hz)
    hleg
  dsimp only at h
  simpa only [hA, hE, cost] using h

/-- At a prescribed physical output, the same comparison retains all
source endpoints and charges the reserved profile of the pinned leg. -/
theorem torusFirstTrees_physicalCumulant_output_le_with_source_marks_of_budgets
    {r d : ℕ} {n t : Fin (r+1) → ℕ}
    (T : RGTorusShape) (D : TorusFirstStepCutoff) (a b : Fin (r+1) → ℝ)
    (P : Fin (r+1) → RGTorusPattern T)
    (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (hB : ∀ v, Set.range (S v).black =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).black : Set HexCoord))
    (hW : ∀ v, Set.range (S v).white =
      ((torusEntropyPatches_cutOpenSelectedPattern T (a v) (b v) (P v)).white : Set HexCoord))
    (hcharts : ∀ v (p : Fin (t v)), ∃ V₀ : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V₀ : Set HexCoord) ∪ (V₀.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, (S v).patch i = some p → (S v).black i ∈ V₀ ∧ (S v).white i ∈ V₀)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (s : ℝ) (hs : 0 ≤ s)
    (coef : Fin (r+1) → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (output : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (root : Fin (2*d))
    (marks : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hmarks : ∀ x ∈ marks, ∃ i, x ∈ rgTorusPatternSupport (P i))
    (ext : FirstTreePatchLabel n → ℝ) (hext : ∀ j, 0 ≤ ext j)
    (profile : FirstTreePatchLabel n → ℝ) (hp : ∀ j, 0 ≤ profile j)
    (Cg u : ℝ) :
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let τ := (torusFirstStepOrientationCharacter y)⁻¹
    let ST v := torusEntropyPatches_quotientPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let support v := rgTorusPatternSupport (P v)
    let g := torusFirstStepActualFastPhysicalValue D.cutoff y
    let C := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    (∀ x, (∑ j, ‖torusFirstTreesTransformExternal K e x j‖ *
      Real.exp (2*s*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S x).1 (output j).1)) ≤ ext x) →
    (∀ x, ‖torusFirstTreesTransformExternal K e x root‖ *
      Real.exp (2*s*torusFirstTreesQuotientEdgeCost Γ
        (torusFirstTreesSelectedSite Γ S x).1 (output root).1) ≤ ext x * profile x) →
    ∀ W B, TorusFirstStepCorrectGramRepresentation D.cutoff Γm τ Cg u W B →
    let cost (x : FirstTreePatchLabel n) := ext x +
      if x.2 then max 1 ‖W (torusFirstStepModeCoordinates (-(S x.1.1).white x.1.2))‖
      else max 1 ‖B (firstNodePatchForm (S x.1.1) D.cutoff.weights x.1.2)‖
    (∑ U : Finset (Fin (2*d)), ENNReal.ofReal (if root ∈ U then
      ‖(monomialBasis d).coord U
        (gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v))‖ *
          Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image output)) else 0)) ≤
        ENNReal.ofReal (∏ v, ‖coef v / (K v).det‖) *
          (ENNReal.ofReal ((∏ j, cost (label j)) * Real.exp (2*s*(3*∑ i, ((support i).card : ℝ))) * ∑ j, profile (label j)) *
          ∑ F : {F : Finset (ForestPair (Fin (r+1))) // F ∈ wickSpanningTrees},
            ∏ j : Fin r, firstTreeSupportEdge (fun x z => 2*torusFirstTreesStencilEdge Γ (2*s) g x z)
              (support (firstTreeLabelledParent F j)) (support j.succ)) := by
  intro Γ Γm τ ST K support g C label hdet hleg hmark W B hrep cost
  obtain ⟨A, E, hAE, hA, hE⟩ :=
    torusFirstTrees_actualSelectedCovariance_gram T D a b P S hB hW hcharts y hy0 hy1 hy2 Cg u W B hrep
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy0]
    · exact hy1
    · exact hy2
  have hsupport v := torusFirstTrees_physicalPatchSupport T (a v) (b v) (P v) (S v) (hB v) (hW v)
  let k := torusFirstTreesStencilEdge Γ (2*s) g
  have h := torusFirstTrees_selectedCumulant_output_le_with_source_marks_of_budgets
    Γ S support (fun v => (hsupport v).1) (fun v => (hsupport v).2) (fun v => (P v).2.2.2)
    K C coef e hdet (fun x => A x.1) (fun x => E x.1) k (torusFirstTrees_stencilEdge_comm Γ _ g)
    output root marks hmarks s hs ext profile hext hp (fun x z _ _ => hAE x.1 z.1)
    (fun x z hx hz => torusFirstTrees_physicalPatch_stencil T D.cutoff a b P S hB hW y hy (2*s) x z hx hz)
    hmark hleg
  dsimp only at h
  simpa only [hA, hE, cost] using h

end TiltedIsing.Impl.RG
