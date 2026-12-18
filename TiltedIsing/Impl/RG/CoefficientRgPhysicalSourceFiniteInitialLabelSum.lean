-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceSingleMark
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMarkProjection
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre

/-! # Recombining the planar interaction labels at a marked ultraviolet vertex -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

/-- Two planar patterns in the same injective chart with the same quotient
pattern have the same dimers. The thin and fat labels are independent of
this identification (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstTrees_projectPlanarPattern_eq_iff_of_joint_chart
    (T : RGTorusShape) (P Q : RGPlanarPattern) {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (hP : (rgPlanarPatternSupportFinset P : Set HexVertex) ⊆ S)
    (hQ : (rgPlanarPatternSupportFinset Q : Set HexVertex) ⊆ S)
    (hiP : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hiQ : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset Q : Set HexVertex)) :
    torusFirstTrees_projectPlanarPattern T P hiP =
        torusFirstTrees_projectPlanarPattern T Q hiQ ↔ P = Q := by
  constructor
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    ext f
    have test (R : RGPlanarPattern) (hf : f ∈ R.1.1) :
        ∃ e : FirstSourceEdge, torusFirstStepSourceEdge e = f ∧
          (torusFirstStepSourceEdge e).1 ∈ (rgPlanarPatternSupportFinset R : Set HexVertex) := by
      refine ⟨(f.1.1, edgeOrientation f.1 f.2), ?_⟩
      have hb := R.blackFirst f hf
      have he : torusFirstStepSourceEdge (f.1.1, edgeOrientation f.1 f.2) = f := by
        have hblack : blackVertex f.1.1 = f.1 := Prod.ext rfl hb.symm
        have hwhite := lozengeNeighbor_edgeOrientation (R.1.2.1 f hf)
        rw [← hblack] at hwhite
        exact Prod.ext hblack (by simpa [torusFirstStepSourceEdge, lozengeNeighbor, hblack, hb] using hwhite)
      refine ⟨he, ?_⟩
      rw [he, rgPlanarPatternSupportFinset_coe]
      exact ⟨f, hf, Or.inl rfl⟩
    have transfer (R R' : RGPlanarPattern)
        (hR : (rgPlanarPatternSupportFinset R : Set HexVertex) ⊆ S)
        (hR' : (rgPlanarPatternSupportFinset R' : Set HexVertex) ⊆ S)
        (hiR : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset R : Set HexVertex))
        (hiR' : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset R' : Set HexVertex))
        (hp : torusFirstTrees_projectPlanarPattern T R hiR =
          torusFirstTrees_projectPlanarPattern T R' hiR') (hf : f ∈ R.1.1) :
        f ∈ R'.1.1 := by
      obtain ⟨e, he, heS⟩ := test R hf
      have hm : e ∈ movingSourcePatternEdges R := by
        rw [movingSourcePatternEdges, Finset.mem_preimage, he]
        exact R.2.1.mem_toFinset.mpr hf
      have hproj := (torusFirstStep_projectedMark_mem_iff T R e hS hR (hR heS) hiR).mpr hm
      rw [hp] at hproj
      have hm' := (torusFirstStep_projectedMark_mem_iff T R' e hS hR' (hR heS) hiR').mp hproj
      rw [movingSourcePatternEdges, Finset.mem_preimage, he] at hm'
      exact R'.2.1.mem_toFinset.mp hm'
    exact ⟨transfer P Q hP hQ hiP hiQ h, transfer Q P hQ hP hiQ hiP h.symm⟩
  · rintro rfl
    rfl

/-- At unit twist, an embedded interaction vertex has the quotient base
coefficient after summing its two planar labels. Extracting a single mark
commutes with this sum and preserves its incidence (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem movingSourceVertexSeries_projected_labelSum_of_joint_chart
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (hT : T ∈ F.tori)
    (P : RGPlanarPattern) (e : FirstSourceEdge) {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (hPS : (rgPlanarPatternSupportFinset P : Set HexVertex) ⊆ S)
    (heS : (torusFirstStepSourceEdge e).1 ∈ S)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hsmall : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) <
      F.cstar * (T.scale : ℝ)) :
    let R := torusFirstTrees_projectPlanarPattern T P hi
    let base := rgTorusLabelledCoefficient F β ξ hT w (fun _ => 1) R
    let E := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
    (∑ b : Bool, MvPowerSeries.constantCoeff
      (movingSourceVertexSeries Q w (.inl (P, b)))) = base ∧
    (∑ b : Bool, MvPowerSeries.coeff (Finsupp.single e 1)
      (movingSourceVertexSeries Q w (.inl (P, b)))) =
      if E ∈ R.1 then base else 0 := by
  intro R base E
  have hsum : (∑ b : Bool, firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (P, b)) =
      base := by
    rw [torusFirstStep_canonicalInputCoefficient_labelSum hβ hξ Q w _ hT P hchart hi hsmall]
    rw [show base = rgTorusLabelledCoefficient F β ξ hT w (fun _ => 1) R from rfl,
      rgTorusLabelledCoefficient, show R.1 = (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) from rfl,
      Finset.prod_image (torusFirstStep_planarEdgeOrbit_injOn T P hi)]
    rfl
  refine ⟨by simpa only [movingSourceVertexSeries_constant] using hsum, ?_⟩
  simp only [movingSourceVertexSeries_singleEdge]
  have hm : E ∈ R.1 ↔ e ∈ movingSourcePatternEdges P :=
    torusFirstStep_projectedMark_mem_iff T P e hS hPS heS hi
  by_cases h : E ∈ R.1
  · simpa only [ite_eq_left h, ite_eq_left (hm.mp h)] using hsum
  · simp only [ite_eq_right h, ite_eq_right (hm.not.mp h), Finset.sum_const_zero]

end TiltedIsing.Impl.RG
