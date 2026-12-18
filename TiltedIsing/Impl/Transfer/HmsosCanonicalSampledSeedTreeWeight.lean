-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedRegularEstimate
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointWinding
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourceMajorant
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointWinding
import TiltedIsing.Impl.RG.TorusFirstStepImageInputPhase
import Mathlib.Tactic

/-! # The physical source reserve on a coherent positive-degree lift -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

private theorem sampledUVCanonicalSites_eq
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (v : Fin (r + 1)) :
    torusFirstStepPatternSites L M p v =
      (rgPlanarPatternSupportFinset (p v).1).image
        (torusFirstStepModeCoordinates ∘ Prod.fst) := by
  let S := (firstTreeCanonicalInputData L M (p v)).2.2
  let loc (x : HexVertex) := -(x.1)
  have hs := congrArg (Finset.image loc) (firstTreeCanonicalInputData_support L M (p v))
  have hneg (x : HexCoord) : -selectedPatchFourierCoord (-x) =
      torusFirstStepModeCoordinates x := by
    ext <;> simp [selectedPatchFourierCoord, torusFirstStepModeCoordinates]
  unfold torusFirstStepPatternSites
  change (Finset.univ.image (fun i => torusFirstStepModeCoordinates (S.white i))) ∪
    (Finset.univ.image (fun i => torusFirstStepModeCoordinates (S.black i))) = _
  rw [Finset.union_comm]
  simpa only [firstTreePatchSupport, Finset.image_union, Finset.image_image, Function.comp_def,
    loc, firstTreePatchWhitePosition, firstTreePatchVertexEquiv, Equiv.coe_fn_mk, hneg] using hs

private theorem sampledUVDiam_image_le
    (V : Finset HexCoord) (f g : HexCoord → HexCoord)
    (h : ∀ u v, torusFirstStepHexNorm (f u - f v) ≤ torusFirstStepHexNorm (g u - g v)) :
    finsetDiam torusFirstStepHexNorm (V.image f) ≤
      finsetDiam torusFirstStepHexNorm (V.image g) := by
  nth_rw 1 [finsetDiam]
  split
  · apply Finset.sup'_le
    rintro ⟨x, y⟩ hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).1
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxy).2
    exact (h u v).trans (le_finsetDiam torusFirstStepHexNorm
      (Finset.mem_image_of_mem g hu) (Finset.mem_image_of_mem g hv))
  · exact finsetDiam_nonneg torusFirstStepHexNorm_nonneg _

private theorem sampledUVTranslatedDiam_eq (V : Finset HexCoord) (a : HexCoord) :
    finsetDiam torusFirstStepHexNorm (V.image (fun x => x + a)) =
      finsetDiam torusFirstStepHexNorm (V.image torusFirstStepModeCoordinates) := by
  have hnorm (x y : HexCoord) :
      torusFirstStepHexNorm ((x + a) - (y + a)) =
        torusFirstStepHexNorm (torusFirstStepModeCoordinates x - torusFirstStepModeCoordinates y) := by
    rw [add_sub_add_right_eq_sub, ← map_sub, torusFirstStepHexNorm_modeCoordinates]
  exact le_antisymm (sampledUVDiam_image_le V _ _ fun x y => (hnorm x y).le)
    (sampledUVDiam_image_le V _ _ fun x y => (hnorm x y).ge)

/-- The source-rooted spatial cost on a coherent lift is bounded by the
actual selected tree-image weights and the original vertex diameters.
The common period, chosen at the source occurrence, disappears from
the tree displacements. This uses the physical support for both
interaction labels and for the free-source word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSourcePathWeight_le_selectedSpatial
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (physical : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hphysical : ∀ v, (physical v).support = rgPlanarPatternSupportFinset (p v).1)
    (a : Fin (r + 1) → HexCoord) (root : Fin (r + 1))
    {n : ℕ} (row col : Fin n → Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1)
    (c : ℝ) (hc : 0 ≤ c) :
    let P v := (firstTreeCanonicalInputData L M (p v)).2.2
    let site v := (hmsosSampledUVTranslateInput (a v - a root) (physical v)).support.image Prod.fst
    (∏ l, Real.exp (c * Real.sqrt (finsetPairDist torusFirstStepHexNorm
      (site (row l).1) (site (col l).1) 0))) *
        (∏ v, Real.exp (c * Real.sqrt (finsetDiam torusFirstStepHexNorm (site v)))) ≤
      (∏ l, firstIntegrationSpatialWeight c (hmsosSampledUVSelectedDisplacement P 0
        (row l) (col l) + torusFirstStepModeCoordinates (a (row l).1 - a (col l).1))) *
        (∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v))) := by
  intro P site
  let V v := ((physical v).support).image Prod.fst
  have hsite (v) : site v = (V v).image (fun x => x + (a v - a root)) := by
    simp only [site, V, sampledUVTranslateInput_support, Finset.image_image, Function.comp_def,
      translateHex]
  have hsites (v) : torusFirstStepPatternSites L M p v =
      (V v).image torusFirstStepModeCoordinates := by
    rw [sampledUVCanonicalSites_eq, ← hphysical, Finset.image_image]
  have hdiam (v) : finsetDiam torusFirstStepHexNorm (site v) = torusFirstStepPatternDiam L M p v := by
    rw [hsite, sampledUVTranslatedDiam_eq, torusFirstStepPatternDiam, hsites]
  simp_rw [hdiam]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro l _
  let i := row l
  let j := col l
  let W := P i.1
  let B := P j.1
  let x := W.white i.2
  let y := if B.patch j.2 = none then B.black j.2 else B.white j.2
  have hx : x ∈ V i.1 := by
    have h := torusFirstStep_white_mem_patternSites L M p i.1 i.2
    rw [hsites] at h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    have he' : u = x := torusFirstStepModeCoordinates.injective he
    simpa only [he'] using hu
  have hy : y ∈ V j.1 := by
    have h : torusFirstStepModeCoordinates y ∈ torusFirstStepPatternSites L M p j.1 := by
      unfold y
      split
      · exact torusFirstStep_black_mem_patternSites L M p j.1 j.2
      · exact torusFirstStep_white_mem_patternSites L M p j.1 j.2
    rw [hsites] at h
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp h
    have he' : u = y := torusFirstStepModeCoordinates.injective he
    simpa only [he'] using hu
  have hx' : x + (a i.1 - a root) ∈ site i.1 := by
    rw [hsite]
    exact Finset.mem_image_of_mem _ hx
  have hy' : y + (a j.1 - a root) ∈ site j.1 := by
    rw [hsite]
    exact Finset.mem_image_of_mem _ hy
  have hdist := finsetPairDist_le torusFirstStepHexNorm (0 : HexCoord) hx' hy'
  have hdisp : hmsosSampledUVSelectedDisplacement P 0 i j +
      torusFirstStepModeCoordinates (a i.1 - a j.1) =
      torusFirstStepModeCoordinates ((x + (a i.1 - a root)) - (y + (a j.1 - a root))) := by
    rw [sampledUVSelectedDisplacement_eq]
    simp only [Pi.zero_apply, sub_self, map_zero, add_zero, x, y, W, B, map_sub, map_add]
    split <;> abel
  change Real.exp (c * Real.sqrt _) ≤ firstIntegrationSpatialWeight c
    (hmsosSampledUVSelectedDisplacement P 0 i j + _)
  change _ ≤ Real.exp (c * Real.sqrt (torusFirstStepHexNorm _))
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hc
  rw [hdisp, torusFirstStepHexNorm_modeCoordinates]
  rw [add_zero] at hdist
  exact hdist

/-- The tree-weight version of the physical source-path bound. -/
theorem hmsosSampledUVSourcePathWeight_le_selected
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (physical : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hphysical : ∀ v, (physical v).support = rgPlanarPatternSupportFinset (p v).1)
    (a : Fin (r + 1) → HexCoord) (root : Fin (r + 1))
    {n : ℕ} (row col : Fin n → Σ v, Fin (firstTreeCanonicalInputData L M (p v)).1)
    (c : ℝ) (hc : 0 ≤ c) :
    let P v := (firstTreeCanonicalInputData L M (p v)).2.2
    let site v := (hmsosSampledUVTranslateInput (a v - a root) (physical v)).support.image Prod.fst
    (∏ l, Real.exp (c * Real.sqrt (finsetPairDist torusFirstStepHexNorm
      (site (row l).1) (site (col l).1) 0))) *
        (∏ v, Real.exp (c * Real.sqrt (finsetDiam torusFirstStepHexNorm (site v)))) ≤
      (∏ l, firstIntegrationTreeSpatialWeight c (hmsosSampledUVSelectedDisplacement P 0
        (row l) (col l) + torusFirstStepModeCoordinates (a (row l).1 - a (col l).1))) *
        (∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v))) := by
  intro P site
  refine (hmsosSampledUVSourcePathWeight_le_selectedSpatial L M p physical hphysical a root
    row col c hc).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro j _
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)) hc)

end TiltedIsing.Impl.Transfer

end
