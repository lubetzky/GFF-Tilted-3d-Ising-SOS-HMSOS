-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCode
public import TiltedIsing.Impl.Transfer.SosPhysicalRestrictedHistoryLaw
import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistorySubwindows

/-! # The planar SOS kernel on the finite history code

The fixed-radius physical
fiber admits a period-free readout of its whole two-step histories.
The same kernel on a fixed tile patch works for all admissible periods.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance planarCodeKernelTileDecidableEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) :=
  Classical.decEq _

/-- Code a local list in the canonical lift of its finite tile patch. -/
def sosPlanarWindowHistoryCodes {β : ℝ} {Ω : Finset (HexVertex × HexVertex)}
    {hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling}
    (L : Finset (SosPlanarWindowComponent β Ω hΩ)) : Finset SosPlanarHistoryCode :=
  L.image (fun x => sosPlanarHistoryCode x.1 x.2.1)

/-- All constituent data in the window list are retained by the code. -/
theorem sosPlanarWindowHistoryCodes_injective {β : ℝ}
    {Ω : Finset (HexVertex × HexVertex)}
    {hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling} :
    Function.Injective (sosPlanarWindowHistoryCodes (β := β) (hΩ := hΩ)) := by
  apply Finset.image_injective
  rintro ⟨P, x⟩ ⟨Q, y⟩ he
  have hp : P = Q := congrArg SosPlanarHistoryCode.pattern he
  subst Q
  congr 1
  apply Subtype.ext
  exact sosPlanarHistoryCode_injective _ P he

/-- Restriction of the canonical list is direct triangle incidence on the
code. Larger observation windows retain the same full components. -/
theorem sosPlanarWindowHistoryCodes_subwindow (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (x : SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω)
    {A W : Finset HexVertex} (hAW : A ⊆ W) :
    sosRestrictPlanarHistoryCodes A
      (sosPlanarWindowHistoryCodes (sosPlanarWindowComponentList β Ω hΩ W x)) =
      sosPlanarWindowHistoryCodes (sosPlanarWindowComponentList β Ω hΩ A x) := by
  rw [← sosPlanarWindowComponentList_subwindow β Ω hΩ x hAW]
  ext d
  simp only [sosRestrictPlanarHistoryCodes, sosPlanarWindowHistoryCodes, Finset.mem_filter,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hd⟩
    exact ⟨m, ⟨hm, hd⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hd⟩, rfl⟩
    exact ⟨⟨m, hm, rfl⟩, hd⟩

/-- The normalized planar law of a coded complete list. Period parameters
are the finiteness witnesses used by the underlying normalization. -/
def sosPlanarHistoryCodeKernel {β : ℝ} (hβ : sosPlanarKernelThreshold ≤ β)
    {n a b : ℕ+} (B : SosEnlargedCoefficientScales n a b β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (A : Finset HexVertex) : PMF (Finset SosPlanarHistoryCode) :=
  (sosPlanarRestrictedKernel hβ n a b B Ω hΩ A).map sosPlanarWindowHistoryCodes

/-- On a fixed patch the entire coded kernel is independent of periods. -/
theorem sosPlanarHistoryCodeKernel_eq_of_commonPatch {β : ℝ}
    (hβ : sosPlanarKernelThreshold ≤ β)
    {n₁ a₁ b₁ n₂ a₂ b₂ : ℕ+}
    (B₁ : SosEnlargedCoefficientScales n₁ a₁ b₁ β)
    (B₂ : SosEnlargedCoefficientScales n₂ a₂ b₂ β)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (A : Finset HexVertex) :
    sosPlanarHistoryCodeKernel hβ B₁ Ω hΩ A =
      sosPlanarHistoryCodeKernel hβ B₂ Ω hΩ A := by
  unfold sosPlanarHistoryCodeKernel
  rw [sosPhysicalRestrictedPlanarKernel_eq_of_commonPatch hβ B₁ B₂ Ω hΩ A]

/-- The actual restricted physical fiber induces exactly the planar
coded law in the common embedded chart. -/
theorem sosPhysicalRestrictedHistoryChart_codeKernel {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)
    {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val |
      SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hnLarge : 6 * (r + historyRadius β + 10) < (n : ℝ))
    (hβ : sosPlanarKernelThreshold ≤ β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (A : Finset HexVertex) :
    let W := Ω.image (projectPeriodicTile n a b)
    let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb
    let lift := G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hnLarge
    let hex := show ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling from
      ⟨planarHistory_reference φ hφ, hΩ⟩
    let canon := sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower
      Ω hΩ hex
    ((Overlap.TypeGas.lawPMF
      (sosOverlapRestrictedLaw B φ hφ hβ' (sosAllowedComponentTypes B φ hφ W))).map
      (fun X => sosPlanarWindowHistoryCodes
        (sosPlanarWindowComponentList β Ω hex A (canon (lift.symm (E.symm X)))))) =
      sosPlanarHistoryCodeKernel hβ B Ω hex A := by
  have h := sosPhysicalRestrictedHistoryChart_kernel B φ hφ Ω hΩ center r hn hb
    G hbox hnLarge hβ hβ' A
  have hc := congrArg (fun p => p.map sosPlanarWindowHistoryCodes) h
  simpa only [sosPlanarHistoryCodeKernel, PMF.map_comp, Function.comp_def] using hc

end
end TiltedIsing.Impl.Transfer
end
