-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeVolumeIdentity

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Lattice-cell partition for the physical base integral

The base-plane integral from the proof of Proposition 6.6 [`prop:physical-height-transfer`] decomposes over the half-open unit cells indexed by
`ℤ²`. This is the measure-theoretic step needed before comparing it with the frozen cellwise
`testPairing` (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge
open scoped ContDiff

/-- The half-open physical cell based at a lattice site. -/
def coordinateChangePhysicalUnitCell (z : ℤ × ℤ) : Set DiagonalPoint :=
  Set.Ico (z.1 : ℝ) ((z.1 : ℝ) + 1) ×ˢ Set.Ico (z.2 : ℝ) ((z.2 : ℝ) + 1)

private theorem coordinateChangePhysicalUnitCell_iUnion :
    ⋃ z : ℤ × ℤ, coordinateChangePhysicalUnitCell z = Set.univ := by
  ext u
  constructor
  · intro _
    trivial
  · intro _
    refine Set.mem_iUnion.mpr ⟨(⌊u.1⌋, ⌊u.2⌋), ?_⟩
    simp only [coordinateChangePhysicalUnitCell, Set.mem_prod, Set.mem_Ico]
    exact ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩⟩

private theorem coordinateChangePhysicalUnitCell_pairwiseDisjoint :
    Pairwise (fun a b => Disjoint (coordinateChangePhysicalUnitCell a)
      (coordinateChangePhysicalUnitCell b)) := by
  intro a b hab
  apply Set.disjoint_left.2
  intro u hua hub
  rcases Set.mem_prod.mp hua with ⟨hua₁, hua₂⟩
  rcases Set.mem_prod.mp hub with ⟨hub₁, hub₂⟩
  have h₁ : a.1 = b.1 := by
    by_contra hne
    have hpair := Set.pairwise_disjoint_Ico_intCast (α := ℝ)
    have hdis := hpair hne
    exact (Set.disjoint_left.mp hdis) hua₁ hub₁
  have h₂ : a.2 = b.2 := by
    by_contra hne
    have hpair := Set.pairwise_disjoint_Ico_intCast (α := ℝ)
    have hdis := hpair hne
    exact (Set.disjoint_left.mp hdis) hua₂ hub₂
  exact hab (Prod.ext h₁ h₂)

/-- Every continuous compactly supported plane test decomposes over the half-open physical unit
cells. This is the unweighted cell partition used to cancel the periodic correction's cell
average when the source test has integral zero. -/
theorem coordinateChange_integral_eq_tsum_unitCells
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) :
    ∫ u : DiagonalPoint, F u =
      ∑' z : ℤ × ℤ, ∫ u in coordinateChangePhysicalUnitCell z, F u := by
  have hbase : Integrable F volume := hF.integrable_of_hasCompactSupport hcompact
  calc
    (∫ u, F u ∂volume) = ∫ u in Set.univ, F u ∂volume := by simp
    _ = ∫ u in (⋃ z : ℤ × ℤ, coordinateChangePhysicalUnitCell z), F u ∂volume := by
      rw [coordinateChangePhysicalUnitCell_iUnion]
    _ = ∑' z : ℤ × ℤ, ∫ u in coordinateChangePhysicalUnitCell z, F u ∂volume :=
      integral_iUnion (fun z => measurableSet_Ico.prod measurableSet_Ico)
        coordinateChangePhysicalUnitCell_pairwiseDisjoint hbase.integrableOn

/-- The physical base integrand is the sum of its unit-cell integrals. Compact support of the
test makes this integrand Lebesgue integrable; the global partition is half-open to avoid
overlap on cell boundaries. -/
theorem coordinateChangePhysicalBaseIntegral_eq_tsum_unitCells
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (F : DiagonalPoint → ℝ)
    (k : ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    ∫ u : DiagonalPoint,
      ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
        (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2) *
        F (coordinateChangeRescale k u) =
      ∑' z : ℤ × ℤ,
        ∫ u in coordinateChangePhysicalUnitCell z,
          ((physicalPalmReferenceHeight M z : ℝ) +
            (α.1 / (1 - α.1 - α.2)) * u.1 +
            (α.2 / (1 - α.1 - α.2)) * u.2) *
            F (coordinateChangeRescale k u) := by
  let g : DiagonalPoint → ℝ := fun u =>
    ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
      (α.1 / (1 - α.1 - α.2)) * u.1 +
      (α.2 / (1 - α.1 - α.2)) * u.2) *
      F (coordinateChangeRescale k u)
  have hphys := coordinateChangePhysicalSignedVolumeDensity_integrable M α F k
    hF hcompact hk
  have hprofile := hphys.integral_prod_left
  have hbase : Integrable g volume := by
    apply hprofile.congr
    filter_upwards with u
    exact coordinateChangePhysicalSignedVolumeDensity_baseSlice M α F k u
  calc
    (∫ u, g u ∂volume) = ∫ u in Set.univ, g u ∂volume := by simp
    _ = ∫ u in (⋃ z : ℤ × ℤ, coordinateChangePhysicalUnitCell z), g u ∂volume := by
      rw [coordinateChangePhysicalUnitCell_iUnion]
    _ = ∑' z : ℤ × ℤ, ∫ u in coordinateChangePhysicalUnitCell z, g u ∂volume :=
      integral_iUnion (fun z => measurableSet_Ico.prod measurableSet_Ico)
        coordinateChangePhysicalUnitCell_pairwiseDisjoint hbase.integrableOn
    _ = _ := by
      apply tsum_congr
      intro z
      apply setIntegral_congr_fun
      · exact (measurableSet_Ico.prod measurableSet_Ico)
      · intro u hu
        rcases Set.mem_prod.mp hu with ⟨hu₁, hu₂⟩
        have hfloor₁ : ⌊u.1⌋ = z.1 := by
          apply Int.floor_eq_iff.mpr
          exact ⟨by exact_mod_cast hu₁.1, by exact_mod_cast hu₁.2⟩
        have hfloor₂ : ⌊u.2⌋ = z.2 := by
          apply Int.floor_eq_iff.mpr
          exact ⟨by exact_mod_cast hu₂.1, by exact_mod_cast hu₂.2⟩
        simp [g, hfloor₁, hfloor₂]

/-! ### Statement — physical unit-cell decomposition

`coordinateChangePhysicalBaseIntegral_eq_tsum_unitCells` states, verbatim:

```lean
theorem coordinateChangePhysicalBaseIntegral_eq_tsum_unitCells
    (M : PlaneHoneycombMatching) (α : DiagonalPoint) (F : DiagonalPoint → ℝ)
    (k : ℝ) (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F) (hk : 0 < k) :
    ∫ u : DiagonalPoint,
      ((physicalPalmReferenceHeight M (⌊u.1⌋, ⌊u.2⌋) : ℝ) +
        (α.1 / (1 - α.1 - α.2)) * u.1 +
        (α.2 / (1 - α.1 - α.2)) * u.2) *
        F (coordinateChangeRescale k u) =
      ∑' z : ℤ × ℤ,
        ∫ u in coordinateChangePhysicalUnitCell z,
          ((physicalPalmReferenceHeight M z : ℝ) +
            (α.1 / (1 - α.1 - α.2)) * u.1 +
            (α.2 / (1 - α.1 - α.2)) * u.2) *
            F (coordinateChangeRescale k u)
```

- `M`, `α`, `F`, and `k` are the source physical matching, slopes, test, and scale.
- The test hypotheses `hF`, `hcompact`, and `hk` supply the integrability established in
  the proof of Proposition 6.6 [`prop:physical-height-transfer`].
- `coordinateChangePhysicalUnitCell z` is the half-open square based at the lattice site `z`;
  the conclusion partitions the source base-plane integral into those cells.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
- This is a decomposition helper only. The scaled-cell change of variables, periodic correction
  sum bound, and source-facing `st_cc_center` declaration remain downstream steps.
-/

end TiltedIsing.Impl.Transfer

end
