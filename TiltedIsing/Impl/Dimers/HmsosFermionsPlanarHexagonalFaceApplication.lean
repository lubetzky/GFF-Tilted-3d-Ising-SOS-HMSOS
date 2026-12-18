-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Kasteleyn

/-!
# Planar finite-window application of the HMSOS pattern identity

The planar finite-volume branch of Corollary 4.9 [`prop:hmsos-fermions`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]. The fixed boundary lift is represented by a complete plane
matching whose mates preserve the finite region. The aligned-height and cube-flip argument
then proves the common relative Kasteleyn phase for all fillings of that region.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge

/-- The planar finite-volume application of the normalized pattern identity in
`lem:pattern-algebra` to a finite interaction window. The common phase is derived from the
fixed boundary lift by the plane relative-sign theorem (Corollary 4.9 [`prop:hmsos-fermions`]; the proof of Corollary 4.9 [`prop:hmsos-fermions`]). -/
theorem hmsosFermions_planarHexagonalFaceApplication
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (c : BipartitePattern E.graph → ℂ)
    (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
    (hpos : ∀ e ∈ E.graph.edges, 0 < K e)
    (M₀ : BipartitePerfectMatching E.graph) :
    ∃ hK : (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det ≠ 0,
      bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
        bipartitePatternPolynomial c M *
          Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0)
        hK (bipartiteSourceInteractionExponential c
          (fun e => (K e : ℂ)) A) := by
  exact honeycombRegion_patternNormalizedIdentity_of_planeExtension
    E T hclosed c K A hpos M₀

/-!
## Statement — `prop:hmsos-fermions#planar-hexagonal-face-application`

Lean statement, verbatim:

```lean
theorem hmsosFermions_planarHexagonalFaceApplication
    {R : Finset HexVertex} {n : ℕ}
    (E : HoneycombRegionEnumeration R n) (T : PlaneHoneycombMatching)
    (hclosed : ∀ v ∈ R, T.mate v ∈ R)
    (c : BipartitePattern E.graph → ℂ)
    (K : Fin n × Fin n → ℝ) (A : Fin n × Fin n → ℂ)
    (hpos : ∀ e ∈ E.graph.edges, 0 < K e)
    (M₀ : BipartitePerfectMatching E.graph) :
    ∃ hK : (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0).det ≠ 0,
      bipartiteFreeExpectation (fun e => (K e : ℂ)) (fun M =>
        bipartitePatternPolynomial c M *
          Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel E.graph (fun e => (K e : ℂ)) 0)
        hK (bipartiteSourceInteractionExponential c
          (fun e => (K e : ℂ)) A)
```

* The finite planar region/window is `R` with its enumeration `E`; `E.graph` is the
  induced finite bipartite honeycomb graph.
* The fixed boundary lift is `T` together with `hclosed`, which says the exterior matching
  closes on the finite region.
* The free dimer weights and source are `K` and `A`; `hpos` is positivity of the liquid
  edge weights, and `M₀` witnesses that the free finite-volume law is nonempty.
* The finite-window interaction coefficients are `c : BipartitePattern E.graph → ℂ`.
* The normalized identity is the existential nonvanishing determinant and the weighted
  matching expectation / normalized Grassmann expectation equality.
* The common relative phase is derived from the shared exterior through
  `honeycombRegion_constantSign_of_planeExtension`; it is not an added premise.
* No parity input is used in this fixed-boundary planar branch.
-/

end TiltedIsing.Impl.Dimers

end
