-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsSourceAlgebra
public import TiltedIsing.Impl.RG.ExactSectorSignedCoordinates

/-! # Actual SOS completion in finite fermion coordinates
§4.2 [`sec:sos-canonical`]. The original collection carrier is reindexed without
changing any coefficients or connectedness and disjointness tests. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance coordinateCompletionSites (n Θ₁ Θ₂ : ℕ+) :
    Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance coordinateCompletionTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The coordinate disjoint-pattern polynomial is exactly the finite
canonical collection sum, with the actual coefficient at every member. -/
theorem sosCanonicalCoordinatePolynomial_eq_sum
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    bipartitePatternPolynomial (sosCanonicalCoordinateCoefficient K hK B)
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) =
      ∑ F ∈ canonicalCompletionCollections M,
        ∏ P ∈ F, ((sosCanonicalCoefficients K hK B P).1.toReal : ℂ) := by
  let s : Finset (Finset (BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂))) :=
    Finset.univ.filter (ExactSectorGoodCollection M)
  have hrestrict :
      ∑ C ∈ s, ∏ P ∈ C, sosCanonicalCoordinateCoefficient K hK B P =
      bipartitePatternPolynomial (sosCanonicalCoordinateCoefficient K hK B)
        (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) := by
    apply Finset.sum_subset
    · intro C hC
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hC).2.1⟩
    · intro C hC hnot
      have hn : ¬ ∀ P ∈ C, ExactSectorConnectedPattern P := by
        intro hc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hC).2,hc⟩)
      push_neg at hn
      obtain ⟨P,hP,hdis⟩ := hn
      exact Finset.prod_eq_zero hP (by simp [sosCanonicalCoordinateCoefficient,hdis])
  rw [← hrestrict]
  apply Finset.sum_bij (fun C _ => C.image (fun P => exactSectorPatternTiles n Θ₁ Θ₂ P.1))
  · intro C hC
    exact exactSectorGoodCollection_image M C (Finset.mem_filter.mp hC).2
  · intro C hC D hD hCD
    exact Finset.image_injective (exactSectorPatternTiles_injective n Θ₁ Θ₂) hCD
  · intro F hF
    refine ⟨exactSectorCollectionPreimage M F hF,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,exactSectorCollectionPreimage_good M F hF⟩,
      exactSectorCollectionPreimage_image M F hF⟩
  · intro C hC
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro P hP
      exact if_pos ((Finset.mem_filter.mp hC).2.2 P hP)
    · intro P hP Q hQ he
      exact exactSectorPatternTiles_injective n Θ₁ Θ₂ he

/-- In the finite canonical regime, the coordinate polynomial is the
real value of the actual canonical completion. Finiteness is needed
only for the finite ENNReal sum, not for the algebraic reindexing. -/
theorem sosCanonicalCoordinatePolynomial_eq_completion_of_finite
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hf : sosCanonicalCompletion K hK B M ≠ ⊤) :
    bipartitePatternPolynomial (sosCanonicalCoordinateCoefficient K hK B)
      (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) =
        ((sosCanonicalCompletion K hK B M).toReal : ℂ) := by
  rw [sosCanonicalCoordinatePolynomial_eq_sum]
  have hterm (F) (hF : F ∈ canonicalCompletionCollections M) :
      (∏ P ∈ F, (sosCanonicalCoefficients K hK B P).1) ≠ ⊤ := by
    exact (lt_of_le_of_lt
      (Finset.single_le_sum (fun _ _ => bot_le) hF) (lt_top_iff_ne_top.mpr hf)).ne
  unfold sosCanonicalCompletion
  rw [ENNReal.toReal_sum hterm]
  simp only [Complex.ofReal_sum, ENNReal.toReal_prod, Complex.ofReal_prod]

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosCanonicalCoordinatePolynomial_eq_sum`

```lean
theorem sosCanonicalCoordinatePolynomial_eq_sum
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)):
 bipartitePatternPolynomial (sosCanonicalCoordinateCoefficient K hK B)
 (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) =
 ∑ F ∈ canonicalCompletionCollections M,
 ∏ P ∈ F, ((sosCanonicalCoefficients K hK B P).1.toReal: ℂ)
```

### `sosCanonicalCoordinatePolynomial_eq_completion_of_finite`

```lean
theorem sosCanonicalCoordinatePolynomial_eq_completion_of_finite
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hf: sosCanonicalCompletion K hK B M ≠ ⊤):
 bipartitePatternPolynomial (sosCanonicalCoordinateCoefficient K hK B)
 (exactSectorMatchingToBipartite n Θ₁ Θ₂ M) =
 ((sosCanonicalCompletion K hK B M).toReal: ℂ)
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
