-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgPatternBridge

/-! # Reference-free planar coefficients on the generic RG carrier

Definition 4.3 [`def:rg-admissible`]; §4.1.1 [`sec:canonical-extension`]; §6.2.3 [`sec:hmsos-rooting`]. A planar pattern not
extendable to an HMSOS reference has coefficient zero, as in the canonical
small-pattern rule. Reference choices for extendable patterns are immaterial.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section
open scoped Classical

/-- Finite edge realization of the generic planar carrier. -/
def hmsosRgPlanarEdges (P : RGPlanarPattern) : Finset (HexVertex × HexVertex) :=
  P.2.1.toFinset

@[simp] theorem hmsosRgPlanarEdges_coe (P : RGPlanarPattern) :
    (hmsosRgPlanarEdges P : Set _) = P.1.1 := Set.Finite.coe_toFinset _

@[simp] theorem hmsosRgPlanarEdges_card (P : RGPlanarPattern) :
    (hmsosRgPlanarEdges P).card = rgPlanarPatternSize P := by
  exact (Set.ncard_eq_toFinset_card _ P.2.1).symm

@[simp] theorem hmsosRgPlanarEdges_support (P : RGPlanarPattern) :
    (triangleSupport (hmsosRgPlanarEdges P) : Set _) = rgPlanarPatternSupport P.1 := by
  ext v
  simp only [Finset.mem_coe,mem_triangleSupport_iff,rgPlanarPatternSupport,Set.mem_setOf_eq]
  simp only [← Finset.mem_coe,hmsosRgPlanarEdges_coe,eq_comm]

theorem hmsosRgPlanarEdges_connected (P : RGPlanarPattern) :
    (honeycomb.induce (triangleSupport (hmsosRgPlanarEdges P) : Set _)).Connected := by
  rw [hmsosRgPlanarEdges_support]
  exact P.2.2.2

/-- Extendability to an actual planar HMSOS reference; no reference is counted as a label. -/
def HmsosRgPlanarExtendable (P : RGPlanarPattern) : Prop :=
  ∃ φ : PlanarFootprintReference, P.1.1 ⊆ φ.tiling

/-- The reference-independent planar coefficient triple, zero on nonextendable patterns. -/
def hmsosRgPlanarParts (β : ℝ) (hR : 2 ≤ historyRadius β) (P : RGPlanarPattern) :
    ENNReal × ENNReal × ENNReal :=
  if h : HmsosRgPlanarExtendable P then
    let φ := Classical.choose h
    (mixedCoefficient φ β hR (hmsosRgPlanarEdges P),
      mixedThinCoefficient φ β hR (hmsosRgPlanarEdges P),
      mixedFatCoefficient φ β hR (hmsosRgPlanarEdges P))
  else (0,0,0)

/-- Any containing reference computes the actual definition. -/
theorem hmsosRgPlanarParts_eq (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : RGPlanarPattern) (φ : PlanarFootprintReference) (hφ : P.1.1 ⊆ φ.tiling) :
    hmsosRgPlanarParts β hR P =
      (mixedCoefficient φ β hR (hmsosRgPlanarEdges P),
        mixedThinCoefficient φ β hR (hmsosRgPlanarEdges P),
        mixedFatCoefficient φ β hR (hmsosRgPlanarEdges P)) := by
  have he : HmsosRgPlanarExtendable P := ⟨φ,hφ⟩
  rw [hmsosRgPlanarParts,dif_pos he]
  exact planarCoefficientParts_locality φ (Classical.choose he) β hR _
    (by simpa using hφ) (by simpa using Classical.choose_spec he)
    (hmsosRgPlanarEdges_connected P)

/-- The finite planar carrier respects the RG translation relation. -/
theorem hmsosRgPlanarEdges_translation (P Q : RGPlanarPattern) (t : HexCoord)
    (ht : Q.1.1 = rgTranslatePlanarEdge t '' P.1.1) :
    hmsosRgPlanarEdges Q = translatedPattern t (hmsosRgPlanarEdges P) := by
  apply Finset.coe_injective
  rw [hmsosRgPlanarEdges_coe,ht]
  simp only [translatedPattern,Equiv.finsetCongr_apply,Finset.coe_map,hmsosRgPlanarEdges_coe]
  rfl

/-- Extendability is transported with the reference under any planar translation. -/
theorem hmsosRgPlanarExtendable_translate (P Q : RGPlanarPattern) (t : HexCoord)
    (ht : Q.1.1 = rgTranslatePlanarEdge t '' P.1.1)
    (hP : HmsosRgPlanarExtendable P) : HmsosRgPlanarExtendable Q := by
  obtain ⟨φ,hφ⟩ := hP
  let v : Cube := (-t.1,-t.2,0)
  have hv : -diagProj v = t := by ext <;> simp [v,diagProj]
  refine ⟨latticeShiftReference v φ,?_⟩
  rw [ht]
  rintro e ⟨f,hf,rfl⟩
  change translatedEdge t f ∈ _
  rw [← hv]
  exact (latticeShiftReference_tiling v φ f).mpr (hφ hf)

/-- Planar R1 covariance for the actual generic coefficient definition,
including the nonextendable branch. -/
theorem hmsosRgPlanarParts_translation (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P Q : RGPlanarPattern) (h : rgPlanarTranslationRelated P Q) :
    hmsosRgPlanarParts β hR P = hmsosRgPlanarParts β hR Q := by
  obtain ⟨t,ht⟩ := h
  have hback : P.1.1 = rgTranslatePlanarEdge (-t) '' Q.1.1 := by
    rw [ht,Set.image_image]
    have hf : rgTranslatePlanarEdge (-t) ∘ rgTranslatePlanarEdge t = id := by
      funext e
      exact translatedEdge_inverse t e
    simpa only [Function.comp_def,Set.image_id] using
      (congrArg (fun f => f '' P.1.1) hf).symm
  by_cases he : HmsosRgPlanarExtendable P
  · obtain ⟨φ,hφ⟩ := he
    let v : Cube := (-t.1,-t.2,0)
    have hv : -diagProj v = t := by ext <;> simp [v,diagProj]
    have hψ : Q.1.1 ⊆ (latticeShiftReference v φ).tiling := by
      rw [ht]
      rintro e ⟨f,hf,rfl⟩
      change translatedEdge t f ∈ _
      rw [← hv]
      exact (latticeShiftReference_tiling v φ f).mpr (hφ hf)
    rw [hmsosRgPlanarParts_eq β hR P φ hφ,
      hmsosRgPlanarParts_eq β hR Q (latticeShiftReference v φ) hψ,
      hmsosRgPlanarEdges_translation P Q t ht,← hv]
    exact (planarCoefficientParts_translation v φ β hR _).symm
  · have hQ : ¬ HmsosRgPlanarExtendable Q := fun hQ =>
      he (hmsosRgPlanarExtendable_translate Q P (-t) hback hQ)
    simp only [hmsosRgPlanarParts,dif_neg he,dif_neg hQ]

end
end TiltedIsing.Impl.RG
