-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
import TiltedIsing.Impl.RG.BulkFirstStepTranslationCarrier
import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching
import Mathlib.Tactic

/-! # The period lifts of a regular torus pattern, by translation

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]: the planar fibre of a regular torus pattern consists of the
period translates of one lift. `torusFirstStep_planarPatternFibre_equiv`
(`TorusFirstStepImageMI2Fibre.lean`) gives an equivalence with the period
lattice, but its value is not exposed. This file gives the equivalence whose
forward map is, by definition, `d ↦ firstBulkTranslatePattern d P₀`
(`torusFirstStepPeriodLiftEquiv`, `torusFirstStepPeriodLiftEquiv_apply`), so that
a sum over the fibre becomes a sum over the translates of `P₀`.

These are proof-structure lemmas, not source statements.
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

/-- A period translation does not change the torus orbit of a black-first edge. -/
theorem torusFirstStep_periodTranslate_edgeOrbit (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (e : HexVertex × HexVertex) (hb : e.1.2 = true) :
    rgPlanarEdgeOrbit T (rgTranslatePlanarEdge d.val e) = rgPlanarEdgeOrbit T e := by
  have hb' : (rgTranslatePlanarEdge d.val e).1.2 = true := hb
  simp only [rgPlanarEdgeOrbit, hb, hb', ite_true]
  apply Prod.ext
  · apply Subtype.ext
    exact (quotientHex_eq_iff _ _ _).2
      ⟨by simp [rgTranslatePlanarEdge, translateHex, add_sub_cancel_left], rfl⟩
  · have h := edgeOrientation_gridTriangleTranslate 1 d.val e.1 e.2
    have htrans : gridTriangleTranslate 1 d.val = translateHex d.val := by
      funext x
      rcases x with ⟨p, b⟩
      change ((p.1 + (1 : ℤ) * d.val.1, p.2 + (1 : ℤ) * d.val.2), b) = (p + d.val, b)
      simp only [one_mul]
      rfl
    simpa only [rgTranslatePlanarEdge, htrans] using h

/-- A period translate of a planar pattern has the same torus edge orbits. -/
theorem torusFirstStep_periodTranslate_edgeImage (T : RGTorusShape)
    (d : rgPeriodLattice T.basis) (P : RGPlanarPattern) :
    (rgPlanarPatternEdges (firstBulkTranslatePattern d.val P)).image (rgPlanarEdgeOrbit T) =
      (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) := by
  have he : rgPlanarPatternEdges (firstBulkTranslatePattern d.val P) =
      (rgPlanarPatternEdges P).image (rgTranslatePlanarEdge d.val) :=
    firstBulkTranslatePattern_edges _ _
  rw [he, Finset.image_image]
  apply Finset.image_congr
  intro e he
  exact torusFirstStep_periodTranslate_edgeOrbit T d e (P.blackFirst e (P.2.1.mem_toFinset.mp he))

/-- Translation preserves the size of a planar pattern. -/
theorem torusFirstStep_translatePattern_size (z : HexCoord) (P : RGPlanarPattern) :
    rgPlanarPatternSize (firstBulkTranslatePattern z P) = rgPlanarPatternSize P := by
  have htr : Function.Injective (rgTranslatePlanarEdge z) := by
    intro e f hef
    simp only [rgTranslatePlanarEdge, translateHex, Prod.mk.injEq] at hef
    exact Prod.ext (Prod.ext (add_right_cancel hef.1.1) hef.1.2)
      (Prod.ext (add_right_cancel hef.2.1) hef.2.2)
  unfold rgPlanarPatternSize
  rw [firstBulkTranslatePattern_set, Set.ncard_image_of_injective _ htr]

/-- Every period translate of a regular lift `P₀` of `P'` projects to `P'`. -/
theorem torusFirstStep_periodTranslate_projection {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P')
    (d : rgPeriodLattice T.basis) :
    torusFirstStepPlanarPatternProjection T (firstBulkTranslatePattern d.val P₀) = some P' := by
  have hsize := torusFirstStep_translatePattern_size d.val P₀
  have hi := (torusFirstStep_regularPlanar_supportInjective F T hT
    (firstBulkTranslatePattern d.val P₀) (by rwa [hsize])).2
  obtain ⟨_, hP₀⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T P₀ P').mp hproj
  refine (torusFirstStepPlanarPatternProjection_eq_some_iff T _ P').mpr ⟨hi, ?_⟩
  apply Subtype.ext
  rw [torusFirstStep_projectPlanarPattern_edges, torusFirstStep_periodTranslate_edgeImage, ← hP₀]
  rfl

/-- The translation map of the period lifts is a bijection onto the planar fibre. -/
theorem torusFirstStep_periodLift_bijective {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P') :
    Function.Bijective (fun d : rgPeriodLattice T.basis =>
      (⟨firstBulkTranslatePattern d.val P₀,
        torusFirstStep_periodTranslate_projection F T hT P₀ hP₀ P' hproj d⟩ :
          {Q : RGPlanarPattern // torusFirstStepPlanarPatternProjection T Q = some P'})) := by
  have hreg₀ := (torusFirstStep_regularPlanar_supportInjective F T hT P₀ hP₀).1
  have hP'edges : P'.1 = (rgPlanarPatternEdges P₀).image (rgPlanarEdgeOrbit T) := by
    obtain ⟨_, hP₀'⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T P₀ P').mp hproj
    rw [← hP₀']
    rfl
  -- `translate (-d)` sends the translate by `d` back to `P₀`.
  have hback (d : rgPeriodLattice T.basis) : P₀.1.1 = Set.image (rgTranslatePlanarEdge
      (-d : rgPeriodLattice T.basis).val) (firstBulkTranslatePattern d.val P₀).1.1 := by
    rw [← firstBulkTranslatePattern_set]
    exact (congrArg (fun Q : RGPlanarPattern => Q.1.1)
      (firstBulkTranslatePattern_inverse d.val P₀)).symm
  constructor
  · intro d d' h
    have h' : firstBulkTranslatePattern d.val P₀ = firstBulkTranslatePattern d'.val P₀ :=
      congrArg Subtype.val h
    obtain ⟨e, _, he⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T P₀
      (firstBulkTranslatePattern d.val P₀) hreg₀
      (torusFirstStep_periodTranslate_edgeImage T d P₀).symm
    have h1 := he (-d) (hback d)
    have h2 := he (-d') (by rw [h']; exact hback d')
    exact neg_injective (h1.trans h2.symm)
  · rintro ⟨Q, hQ⟩
    obtain ⟨hi, hQ'⟩ := (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P').mp hQ
    have hedges : (rgPlanarPatternEdges P₀).image (rgPlanarEdgeOrbit T) =
        (rgPlanarPatternEdges Q).image (rgPlanarEdgeOrbit T) := by
      rw [← hP'edges, ← hQ']
      rfl
    obtain ⟨e, he, _⟩ := torusFirstStep_planarPeriodTranslate_of_liftChart T P₀ Q hreg₀ hedges
    have hshift : firstBulkTranslatePattern e.val Q = P₀ := by
      apply Subtype.ext
      apply Subtype.ext
      exact (firstBulkTranslatePattern_set _ _).trans he.symm
    refine ⟨-e, Subtype.ext ?_⟩
    change firstBulkTranslatePattern (-e.val) P₀ = Q
    rw [← hshift]
    exact firstBulkTranslatePattern_inverse e.val Q

/-- **The period lifts of a regular torus pattern (exposed).** If a planar pattern
`P₀` below `n / (18 C)` projects to the torus pattern `P'`, the planar patterns
projecting to `P'` are the translates `firstBulkTranslatePattern d P₀`, one for each
period `d`. -/
@[expose] noncomputable def torusFirstStepPeriodLiftEquiv {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P') :
    rgPeriodLattice T.basis ≃
      {Q : RGPlanarPattern // torusFirstStepPlanarPatternProjection T Q = some P'} :=
  Equiv.ofBijective _ (torusFirstStep_periodLift_bijective F T hT P₀ hP₀ P' hproj)

/-- The value of `torusFirstStepPeriodLiftEquiv` is the translate. -/
theorem torusFirstStepPeriodLiftEquiv_apply {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P')
    (d : rgPeriodLattice T.basis) :
    (torusFirstStepPeriodLiftEquiv F T hT P₀ hP₀ P' hproj d).val =
      firstBulkTranslatePattern d.val P₀ := rfl

/-- **Sums over the planar fibre are sums over the period translates.** -/
theorem torusFirstStep_tsum_planarFibre_eq_tsum_translates {Ξ : Type} [TopologicalSpace Ξ]
    {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori) (P₀ : RGPlanarPattern)
    (hP₀ : (rgPlanarPatternSize P₀ : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (P' : RGTorusPattern T) (hproj : torusFirstStepPlanarPatternProjection T P₀ = some P')
    (f : RGPlanarPattern → α) :
    ∑' Q : {Q : RGPlanarPattern // torusFirstStepPlanarPatternProjection T Q = some P'},
        f Q.val =
      ∑' d : rgPeriodLattice T.basis, f (firstBulkTranslatePattern d.val P₀) := by
  rw [← (torusFirstStepPeriodLiftEquiv F T hT P₀ hP₀ P' hproj).tsum_eq]
  rfl

end TiltedIsing.Impl.RG

/-! ## Statements (steps in the proof of Lemma 5.36 [`lem:finite-size-source-kernels`])

* `torusFirstStepPeriodLiftEquiv` (+ `_apply`, `torusFirstStep_periodLift_bijective`) —
  for a planar pattern `P₀` of size `< n/(18C)` on a torus `T ∈ F.tori` projecting to
  `P'`, the map `d ↦ firstBulkTranslatePattern d P₀` is an equivalence of the period
  lattice with the planar fibre `{Q // proj Q = some P'}`; its value is exposed (`rfl`).
  Premises: `hT`, the size bound `hP₀`, the projection `hproj`. No constants.
* `torusFirstStep_tsum_planarFibre_eq_tsum_translates` — a `tsum` over that fibre is the
  `tsum` over the translates (no summability premise: reindexing by an equivalence).
* Helpers: `torusFirstStep_periodTranslate_edgeOrbit` (re-proof of the private
  `periodTranslate_edgeProjection` of `TorusFirstStepImagePatternFibre.lean`), `torusFirstStep_periodTranslate_edgeImage`,
  `torusFirstStep_translatePattern_size`, `torusFirstStep_periodTranslate_projection`.
-/
