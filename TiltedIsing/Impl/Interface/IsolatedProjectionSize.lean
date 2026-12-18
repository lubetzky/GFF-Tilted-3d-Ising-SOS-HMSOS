-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.IsolatedRemovedFaces
public import TiltedIsing.Impl.Interface.ExpandedFootprintClosureCount

/-! # The isolated-component three-excess bound

`prop:interface-perturbed-expanded-footprints#projection-size-bound`,
the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. The three configurations are the actual raw isolated
reconstructions; their fixed ends, removed-face containment, exact
excess identity and stage-energy ordering are all proved dependencies.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Every actual inverse-step defect has nonnegative physical excess. -/
theorem axisTorusDefect_energy_nonneg {i : Fin 3} {τ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i τ) :
    (0 : ℝ) ≤ (TiltedIsing.isingEnergy n d.configuration : ℝ) -
      TiltedIsing.isingEnergy n τ := by
  have h := isingEnergy_tetris_le n Θ₁ Θ₂ d.periodicBubbleFree.choose
    d.configuration d.periodicBubbleFree.choose_spec.1 i
  rw [d.tetrisImage] at h
  exact sub_nonneg.mpr (Nat.cast_le.mpr h)

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Energy increases at the last two isolated reconstruction steps.
This follows from exact physical energy additivity and the actual
inverse-step sorting images, not from assumed isolated admissibility. -/
theorem interfaceRestrictedStages_energy_mono
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop) :
    (TiltedIsing.isingEnergy n
      (interfaceRestrictedIntermediate X.lower X.verticalDefects keep) : ℝ) ≤
      TiltedIsing.isingEnergy n (interfaceRestrictedOutput X.lower X.verticalDefects keep) ∧
    (TiltedIsing.isingEnergy n (interfaceRestrictedOutput X.lower X.verticalDefects keep) : ℝ) ≤
      TiltedIsing.isingEnergy n (interfaceRestrictedInterface X keep) := by
  constructor
  · apply sub_nonneg.mp
    rw [interfaceRestrictedOutput_energy X keep]
    exact Finset.sum_nonneg (fun d _ => axisTorusDefect_energy_nonneg d)
  · apply sub_nonneg.mp
    rw [interfaceRestrictedInterface_energy X keep]
    exact Finset.sum_nonneg (fun d _ => axisTorusDefect_energy_nonneg d)

/-- Removed faces descend to the physical quotient without any
extra saturation or lift assumption on the target patch. -/
theorem interfaceQuotientFaces_removed_subset_of_lift
    (σ τ : Cube → Bool) (P : Set OrientedReferenceFace)
    (h : orientedReferenceFaces τ \ orientedReferenceFaces σ ⊆ P) :
    interfaceQuotientFaces n Θ₁ Θ₂ τ \ interfaceQuotientFaces n Θ₁ Θ₂ σ ⊆
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P := by
  rintro q ⟨⟨r, hr, rfl⟩, hn⟩
  exact ⟨r, h ⟨hr, fun hs => hn ⟨r, hs, rfl⟩⟩, rfl⟩

/-- The actual triangle union of the three raw isolated stages,
eq. (3.33) [`eq:interface-perturbed-expanded-footprint`]. -/
def interfaceIsolatedChangedTriangles
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set HexVertex :=
  let keep := fun D => D = C
  projectCubeSet {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
    projectCubeSet {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
    projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c}

/-- `prop:interface-perturbed-expanded-footprints#projection-size-bound`,
the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]: the projected union adds at most `3 E_C` elementary
triangle orbits outside the old support, and its reference tiling
closure adds at most `3 E_C` lozenge orbits. -/
theorem interfaceExpandedFootprint_projectionSizeBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    let E := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
    let W := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P
    (((quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceIsolatedChangedTriangles X C) \
      interfaceQuotientPatternTriangles W).ncard : ℝ) ≤ 3 * E ∧
    (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceExpandedFootprint X C) \ W).ncard : ℝ) ≤ 3 * E := by
  let keep := fun D => D = C
  let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
  let E := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
  let W := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P
  have hp := interfaceRestrictedStages_periodic X keep
  let H : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, hp.1⟩
  let S : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, hp.2.1⟩
  let I : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨_, hp.2.2⟩
  have hr := interfaceIsolatedComponent_removedFaces X C
  have hc := interfaceChangedTriangleOrbits_three_le_of_removed H S I φ hφ W
    (interfaceQuotientFaces_removed_subset_of_lift _ _ P hr.1)
    (interfaceQuotientFaces_removed_subset_of_lift _ _ P hr.2.1)
    (interfaceQuotientFaces_removed_subset_of_lift _ _ P hr.2.2)
  have hm := interfaceRestrictedStages_energy_mono X keep
  have he := interfaceIsolatedComponent_excess X C
  have ha := interfaceMonotoneReference_area φ hφ
  have hcR := (show (_ : ℝ) ≤ _ from Int.cast_le.mpr hc)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at hcR
  have harea : (TiltedIsing.isingEnergy n φ.1 : ℝ) = torusArea n Θ₁ Θ₂ := by
    exact_mod_cast ha
  have ht : (((quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceIsolatedChangedTriangles X C) \
      interfaceQuotientPatternTriangles W).ncard : ℝ) ≤ 3 * E := by
    simp only [interfaceIsolatedChangedTriangles, Set.image_union]
    change (((interfaceChangedTriangleOrbits H φ ∪ interfaceChangedTriangleOrbits S φ ∪
      interfaceChangedTriangleOrbits I φ) \ interfaceQuotientPatternTriangles W).ncard : ℝ) ≤ 3 * E
    change (TiltedIsing.isingEnergy n H.1 : ℝ) ≤ TiltedIsing.isingEnergy n S.1 ∧
      (TiltedIsing.isingEnergy n S.1 : ℝ) ≤ TiltedIsing.isingEnergy n I.1 at hm
    change (TiltedIsing.isingEnergy n I.1 : ℝ) - TiltedIsing.isingEnergy n φ.1 = E at he
    linarith
  refine ⟨ht, ?_⟩
  have hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    rintro q ⟨r, hr, rfl⟩
    exact ⟨r, interfaceBaseFootprintComponents_subset X.lower X.verticalDefects C hr, rfl⟩
  have hOld : (quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectedFootprintTriangleSupport P) ⊆
      interfaceQuotientPatternTriangles W := by
    rintro v ⟨u, ⟨q, hq, hu⟩, rfl⟩
    exact ⟨u, ⟨q, ⟨q, hq, rfl⟩, hu⟩, rfl⟩
  have hc := interfaceReferenceTilingClosure_added_ncard_le φ hφ W hWφ
    (projectedFootprintTriangleSupport P ∪ interfaceIsolatedChangedTriangles X C)
  have hs : ((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
      (projectedFootprintTriangleSupport P ∪ interfaceIsolatedChangedTriangles X C)) \
      interfaceQuotientPatternTriangles W) =
      ((quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceIsolatedChangedTriangles X C) \
        interfaceQuotientPatternTriangles W) := by
    rw [Set.image_union, Set.union_sdiff_distrib, Set.diff_eq_empty.mpr hOld, Set.empty_union]
  rw [hs] at hc
  have hclosure : interfaceReferenceTilingClosure φ.1
      (projectedFootprintTriangleSupport P ∪ interfaceIsolatedChangedTriangles X C) =
      interfaceExpandedFootprint X C := by
    simp only [interfaceExpandedFootprint, interfaceIsolatedChangedTriangles, P, Set.union_assoc]
  rw [hclosure] at hc
  exact (Nat.cast_le.mpr hc).trans ht

end
end TiltedIsing.Impl.Interface

/-!
## `prop:interface-perturbed-expanded-footprints#projection-size-bound`

```lean
theorem interfaceExpandedFootprint_projectionSizeBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    let E := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
    let W := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P
    (((quotientHex (diagonalLattice n Θ₁ Θ₂) '' interfaceIsolatedChangedTriangles X C) \
      interfaceQuotientPatternTriangles W).ncard : ℝ) ≤ 3 * E ∧
    (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceExpandedFootprint X C) \ W).ncard : ℝ) ≤ 3 * E
```

* Every actual base component: `X C`; `C` is a connected component of the
  existing base-overlap graph, with no extra source hypothesis.
* Prescribed tilted sector and monotone reference: implicit `n Θ₁ Θ₂ φ hφ`.
* Original footprint `P_C`: the local `P`, from the existing component carrier.
* Allocated excess `E_C`: the local `E`, from that same carrier. The proof
  establishes `interfaceIsolatedComponent_excess`; it does not redefine E.
* Three isolated reconstructed surfaces: `interfaceIsolatedChangedTriangles X C`
  unfolds to the three spin-disagreement projections of
  `interfaceRestrictedIntermediate`, `interfaceRestrictedOutput`, and
  `interfaceRestrictedInterface`, retaining exactly `fun D => D = C`.
* Triangle union outside the old support: the first set difference by
  `interfaceQuotientPatternTriangles W`; the first conjunct gives `≤ 3 * E`.
* Reference-tiling closure: the existing `interfaceExpandedFootprint X C`.
* Added lozenges: its actual physical face-orbit image minus `W`; the second
  conjunct gives `≤ 3 * E`. Occupied-side and direction labels are retained.
* Quotient convention: triangle orbits use `diagonalLattice`; lozenge orbits
  use the physical quotient, exactly as for the source periodic footprints.
* Constants: the literal absolute factor 3. No independent-deletion,
  admissibility, energy-allocation or area-bound premise is added.
-/
