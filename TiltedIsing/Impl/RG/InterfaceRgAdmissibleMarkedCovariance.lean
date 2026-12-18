-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleMarkedInsertion
public import TiltedIsing.Impl.RG.CanonicalTranslationGeometry
import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClassTranslation

/-! # Translation covariance of the interface witness family -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical

private theorem presentation_tiles_cast {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    {s s' : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (h : s = s') (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root) :
    (h ▸ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s' root).tiles = p.tiles := by
  cases h
  rfl

/-- Translating a six-class interface witness preserves the presentation and the
minimum size at the doubled interface budget (§4 [`sec:model-grassmann`]). -/
theorem interfaceSixClassFamily_translate {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (hW : W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂) (t : HexCoord) :
    W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) ∈
      interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨hsize, root, p, hp⟩ := hW
  let V := W.image (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t))
  let p' := hmsosRgSixClassTranslatePresentation p t
  have hV : p'.tiles = V := by
    change periodicTilePattern n Θ₁ Θ₂ (canonicalPatternTranslation t (p.physicalSubpattern p.tiles)) = V
    rw [hmsosRgSixClass_periodicTilePattern_translate,
      p.physicalSubpattern_pattern p.tiles (Finset.Subset.refl _), hp]
  have hc : W.card = V.card := p'.size_eq.symm.trans (congrArg Finset.card hV)
  refine ⟨?_, canonicalVertexTranslation n Θ₁ Θ₂ t root, hc ▸ p', ?_⟩
  · rwa [← hc]
  · rw [presentation_tiles_cast hc p']
    exact hV

/-! ## Statement (§4.1.3 [`sec:hmsos-rg-verification`])
The source witness family on each torus is the family with the fixed six-class
parameters and size cutoff at the interface budget. The torus and period
arguments identify the exact RG edge-orbit carrier. The theorem transports the
whole family under every quotient translation, with equivalence of membership.
-/

/-- The interface witness family on the RG carrier is translation covariant. -/
theorem interfaceRgMarkedFamily_translation_covariant {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P Q : RGTorusPattern T) (hPQ : rgTorusTranslationRelated T P Q) :
    P ∈ interfaceRgMarkedFamily U β T hL ↔ Q ∈ interfaceRgMarkedFamily U β T hL := by
  obtain ⟨t, ht⟩ := hmsosRgPattern_translation T n Θ₁ Θ₂ hL P Q hPQ
  have hforward : interfaceRgWitnessEdges T hL Q =
      (interfaceRgWitnessEdges T hL P).image
        (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ t)) := by
    unfold interfaceRgWitnessEdges
    rw [ht, hmsosRgSixClass_periodicTilePattern_translate]
  have hreverse : interfaceRgWitnessEdges T hL P =
      (interfaceRgWitnessEdges T hL Q).image
        (Sym2.map (canonicalVertexTranslation n Θ₁ Θ₂ (-t))) := by
    unfold interfaceRgWitnessEdges
    rw [← hmsosRgSixClass_periodicTilePattern_translate, ht, canonicalPatternTranslation_inverse]
  constructor
  · intro hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hforward]
    exact interfaceSixClassFamily_translate U β n Θ₁ Θ₂ _ (Finset.mem_filter.mp hP).2 t
  · intro hQ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hreverse]
    exact interfaceSixClassFamily_translate U β n Θ₁ Θ₂ _ (Finset.mem_filter.mp hQ).2 (-t)

end TiltedIsing.Impl.RG
end
