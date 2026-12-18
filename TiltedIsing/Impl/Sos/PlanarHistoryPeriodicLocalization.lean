-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryBoxWindows

/-! # Exhaustive actual periodic history localization from the source union

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The coordinate box is chosen from the
prescribed physical pattern before the history. Both actual source stages
are confined using their own embedded transverse neighborhoods, yielding
the actual `SosEmbeddedHistory` restriction needed by the inverse carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicLocalizationTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every actual source summand is localized to the same prescribed
physical box, with a universal one-step enlargement. All confinement
inputs are derived from the actual source summand and patch equations. -/
theorem planarHistory_periodicHistory_localization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, ∀ j : Fin 3,
      L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hV : ∀ i : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
      (nbhd2 (axisPlanePoint (i.castAdd 1) ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube))))
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂))) :
    ∀ c : Cube, (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube) →
      h.intermediate c = φ.1 c ∧ h.finalSurface c = φ.1 c := by
  let W₀ := planarHistory_cubeBox L U
  let W₁ := planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1)
  let N := planarHistory_faceNeighborWindow W₀
  let A := planarHistory_windowFaceMask h.intermediate N
  let V₀ := nbhd2 (axisPlanePoint 0 '' (W₁ : Set Cube))
  let V₁ := nbhd2 (axisPlanePoint 1 '' (W₁ : Set Cube))
  have hW : W₀ ⊆ W₁ := planarHistory_cubeBox_subset_expanded L U
  have hN : N ⊆ W₁ := planarHistory_faceNeighborWindow_subset_box L U
  have hAW₀ (q) (hq : q ∈ planarHistory_periodicPatternFaces φ hφ Q) : q.1.1 ∈ W₀ :=
    (planarHistory_mem_cubeBox L U q.1.1).mpr (hbox q hq)
  have hAW₁ (q) (hq : q ∈ planarHistory_periodicPatternFaces φ hφ Q) : q.1.1 ∈ W₁ := hW (hAW₀ q hq)
  have hAV₀ : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, axisPlanePoint 0 q.1.1 ∈ V₀ :=
    fun q hq => mem_nbhd2_of_sqStarDist_le (Set.mem_image_of_mem _ (hAW₁ q hq))
      (by simp [sqStarDist_eq_supDist])
  have hNV₀ : nbhd2 (planarHistory_periodicOuterSupportSheet φ hφ h Q : Set Square) ⊆ V₀ :=
    planarHistory_nbhd2_mono (planarHistory_outerSupportSheet_subset_windowProjection φ hφ h Q W₁ hAW₁)
  have hHchanges (c) (hc : h.intermediate c ≠ φ.1 c) :
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W₀ : Set Cube) :=
    planarHistory_periodicIntermediate_box B φ hφ h Q hQ hi V₀ hAV₀ hNV₀ (hV 0) L U hbox c hc
  have himages : ∀ g : HistoryInnerDefect h, ∀ q ∈ historyInnerFootprint h g,
      ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r =
        quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q :=
    planarHistory_periodicInnerFootprint_representatives B φ hφ h Q hQ hi W₀ hAW₀ hHchanges
  have hA : (A : Set _) ⊆ orientedReferenceFaces h.intermediate :=
    fun q hq => ((planarHistory_mem_windowFaceMask _ _ q).mp hq).2
  have hAV₁ : ∀ q ∈ A, axisPlanePoint 1 q.1.1 ∈ V₁ := by
    intro q hq
    exact mem_nbhd2_of_sqStarDist_le
      (Set.mem_image_of_mem _ (hN ((planarHistory_mem_windowFaceMask _ _ q).mp hq).1))
      (by simp [sqStarDist_eq_supDist])
  have hD₁ : (planarHistory_periodicInnerSupportSheet h A : Set Square) ⊆
      axisPlanePoint 1 '' (W₁ : Set Cube) :=
    (planarHistory_innerSupportSheet_subset_windowProjection h N).trans (Set.image_mono hN)
  have hNV₁ : nbhd2 (planarHistory_periodicInnerSupportSheet h A : Set Square) ⊆ V₁ :=
    planarHistory_nbhd2_mono hD₁
  have hAbox : ∀ q ∈ A, ∀ j : Fin 3,
      L j - 1 ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j + 1 := by
    intro q hq
    exact (planarHistory_mem_cubeBox _ _ q.1.1).mp
      (hN ((planarHistory_mem_windowFaceMask _ _ q).mp hq).1)
  have hFchanges (c) (hc : h.finalSurface c ≠ h.intermediate c) :
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∈
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) '' (W₁ : Set Cube) :=
    planarHistory_periodicFinal_relative_box h A hA himages V₁ hAV₁ hNV₁ (hV 1)
      (fun j => L j - 1) (fun j => U j + 1) hAbox c hc
  intro c hc
  have hH : h.intermediate c = φ.1 c := by
    by_contra hn
    exact hc ((Set.image_mono hW) (hHchanges c hn))
  have hF : h.finalSurface c = h.intermediate c := by
    by_contra hn
    exact hc (hFchanges c hn)
  exact ⟨hH, hF.trans hH⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicLocalization

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicHistory_localization`

```lean
theorem planarHistory_periodicHistory_localization {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
 (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Q: Finset (HexVertex × HexVertex)) (hQ: (Q: Set _) ⊆ surfacePlaquetteImage φ.1)
 (L U: Fin 3 → ℤ)
 (hbox: ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, ∀ j: Fin 3,
 L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
 (hV: ∀ i: Fin 2, Set.InjOn
 (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
 (nbhd2 (axisPlanePoint (i.castAdd 1) ''
 (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1): Set Cube))))
 (h: twoStepHistory n Θ₁ Θ₂ φ hφ)
 (hi: sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂))):
 ∀ c: Cube, (QuotientAddGroup.mk c: Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
 (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1): Set Cube) →
 h.intermediate c = φ.1 c ∧ h.finalSurface c = φ.1 c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
