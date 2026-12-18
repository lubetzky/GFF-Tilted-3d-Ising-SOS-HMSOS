-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTreeWeight
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularOutputWeight
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointWinding
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import Mathlib.Tactic

/-! # Joint source-path and exterior-diameter reserve -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The positive-degree lift pays its output diameter and its physical
source-path cost simultaneously. Both use the same contraction lines.
Allocate `c + 2 * cD` to the line row and `2 * cD` to each exterior row.
The remaining vertex weight depends only on the original input sizes
and diameters (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSourcePath_outputDiameterWeight_le
    {T : RGTorusShape} {r e : ℕ}
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (physical : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hphysical : ∀ v, (physical v).support = rgPlanarPatternSupportFinset (p v).1)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (root : Fin (r + 1))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (row col : Fin S.toList.length → Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1)
    (hends : ∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (l : Fin e → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (x : Fin e → HexCoord) (c cD : ℝ) (hc : 0 ≤ c) (hcD : 0 ≤ cD) :
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let R := torusFirstStepModeCoordinates
    let base (i : Fin e) := if (l i).2 then R (-(patch (l i).1.1).white (l i).1.2)
      else firstBalanceBlackCentre (patch (l i).1.1) (l i).1.2
    let site v := (hmsosSampledUVTranslateInput (Z v - Z root : rgPeriodLattice T.basis).val
      (physical v)).support.image Prod.fst
    let tree i := hmsosSampledUVSelectedDisplacement patch 0 (row i) (col i) +
      R (Z (row i).1 - Z (col i).1 : rgPeriodLattice T.basis).val
    let spatial := (∏ i, Real.exp (c * Real.sqrt (finsetPairDist torusFirstStepHexNorm
      (site (row i).1) (site (col i).1) 0))) *
      ∏ v, Real.exp (c * Real.sqrt (finsetDiam torusFirstStepHexNorm (site v)))
    let diameter := finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T)
      (fun i => -torusFirstStepModeQuotientEquiv T (x i : HexCoord ⧸ rgPeriodLattice T.basis))
    spatial * Real.exp (cD * Real.sqrt diameter) ≤
      (∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v) +
        2 * cD * (rgPlanarPatternSize (p v).1 : ℝ))) *
      (∏ i, firstIntegrationSpatialWeight (c + 2 * cD) (tree i)) *
      ∏ i, Real.exp (2 * cD * Real.sqrt
        (1 + ‖jetShellSite (base i - R (-(x i - (Z (l i).1.1).val)))‖)) := by
  intro patch R base site tree spatial diameter
  have hblack v j : blackVertex ((patch v).black j) ∈ rgPlanarPatternSupportFinset (p v).1 := by
    have h : firstTreePatchVertexEquiv (blackVertex ((patch v).black j)) ∈
        (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv := by
      rw [← firstTreeCanonicalInputData_support L M (p v)]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact (firstTreePatchVertexEquiv.injective he) ▸ hi
  have hwhite v j : whiteVertex ((patch v).white j) ∈ rgPlanarPatternSupportFinset (p v).1 := by
    have h : firstTreePatchVertexEquiv (whiteVertex ((patch v).white j)) ∈
        (rgPlanarPatternSupportFinset (p v).1).image firstTreePatchVertexEquiv := by
      rw [← firstTreeCanonicalInputData_support L M (p v)]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
    exact (firstTreePatchVertexEquiv.injective he) ▸ hi
  have hn : 0 < (firstTreeCanonicalInputData L M (p root)).1 := by
    rw [firstTreeCanonicalInputData_size]
    exact rgPlanarPatternSize_pos _
  let j₀ := (⟨0, hn⟩ : Fin (firstTreeCanonicalInputData L M (p root)).1)
  have hsource := hmsosSampledUVSourcePathWeight_le_selectedSpatial L M p physical hphysical
    (fun v => (Z v).val) root row col c hc
  change spatial ≤ (∏ i, firstIntegrationSpatialWeight c (tree i)) *
    ∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v)) at hsource
  let black (i : Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1) :=
    firstBalanceBlackCentre (patch i.1) i.2 - R (Z i.1).val
  let white (i : Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1) :=
    R (-(patch i.1).white i.2) - R (Z i.1).val
  have htree i : black (col i) - white (row i) = tree i := by
    dsimp only [black, white, tree, R]
    rw [sampledUVSelectedDisplacement_eq]
    simp only [Pi.zero_apply, sub_self, map_zero, add_zero, map_neg, map_sub, AddSubgroup.coe_sub]
    unfold firstBalanceBlackCentre
    have hneg (u : HexCoord) : selectedPatchFourierCoord (-u) =
        -torusFirstStepModeCoordinates u := by
      ext <;> simp [selectedPatchFourierCoord, torusFirstStepModeCoordinates]
    split <;> simp only [hneg] <;> abel
  have hext i : (if (l i).2 then white (l i).1 else black (l i).1) - R (-x i) =
      base i - R (-(x i - (Z (l i).1.1).val)) := by
    dsimp only [base, black, white]
    split <;> simp only [map_neg, map_sub] <;> abel
  have hnorm (v w : HexCoord) : jetShellSite v - jetShellSite w = jetShellSite (v - w) := by
    apply Complex.ext <;> simp [jetShellSite]
  have hdiam := lastMode_movingRegularForest_outputDiameterWeight_le (T := T)
    (fun v => (p v).1) patch hblack hwhite Z S hS row col hends root j₀ l x cD hcD
  change Real.exp (cD * Real.sqrt diameter) ≤
    ((∏ v, Real.exp (2 * cD * (rgPlanarPatternSize (p v).1 : ℝ))) *
      ∏ i, firstIntegrationSpatialWeight (2 * cD) (black (col i) - white (row i))) *
    ∏ i, Real.exp (2 * cD * Real.sqrt (1 +
      ‖jetShellSite (if (l i).2 then white (l i).1 else black (l i).1) - jetShellSite (R (-x i))‖))
    at hdiam
  simp only [htree, hnorm, hext] at hdiam
  have hspatial : 0 ≤ spatial := by unfold spatial; positivity
  have hsource' : 0 ≤ (∏ i, firstIntegrationSpatialWeight c (tree i)) *
        ∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v)) := by
    unfold firstIntegrationSpatialWeight
    positivity
  refine (mul_le_mul hsource hdiam (Real.exp_nonneg _) hsource').trans_eq ?_
  have hsplit i : firstIntegrationSpatialWeight (c + 2 * cD) (tree i) =
      firstIntegrationSpatialWeight c (tree i) * firstIntegrationSpatialWeight (2 * cD) (tree i) := by
    unfold firstIntegrationSpatialWeight
    rw [← Real.exp_add, add_mul]
  simp only [hsplit, Real.exp_add, Finset.prod_mul_distrib]
  ring

end TiltedIsing.Impl.Transfer

end
