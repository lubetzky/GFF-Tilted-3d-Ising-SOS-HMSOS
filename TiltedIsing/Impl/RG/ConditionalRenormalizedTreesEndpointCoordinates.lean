-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
public import TiltedIsing.Impl.RG.FirstSourcesGlobalKernel
import Mathlib.Tactic

/-! # Exact exterior transport of the first-step coordinates

The first-step basis is ordered by color and the chosen
site enumeration. A fixed exterior order on physical occurrences can
differ. The map below transports the actual words, and keeps the resulting
permutation sign explicitly. No equality of norms is used as a substitute
for equality of interactions.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable [LinearOrder FieldOccurrence]

/-- Exterior word with its exact coordinate sign in the fixed occurrence
basis. This is valid for every distinct tuple, in every degree. -/
theorem initialEndpoint_word_eq_signedBasis {n : ℕ}
    (v : Fin n → FieldOccurrence) (hv : Function.Injective v) :
    initialEndpoint_word v = initialEndpoint_orderingSign v •
      initialEndpoint_exteriorBasis (Finset.univ.image v) := by
  have h := initialEndpoint_orderedSupport_word (fun _ => (1 : ℂ)) v hv
  simp only [initialEndpoint_orderedSupport, mul_one, one_smul] at h
  have he : @Finset.image (Fin n) FieldOccurrence
      (fun a b => LinearOrder.toDecidableEq a b) v Finset.univ = Finset.univ.image v := by
    ext y
    simp
  rw [he] at h
  obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign v hv
  rcases Int.units_eq_one_or σ.sign with hsign | hsign
  · simpa [hσ, hsign] using h
  · simpa [hσ, hsign] using congrArg Neg.neg h

/-- The generator map sends each actual finite-window color/site generator
to its physical occurrence; it does not change the Grassmann word order. -/
@[expose] noncomputable def initialEndpoint_windowGeneratorMap
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) :
    GeneratorSpace n →ₗ[ℂ] (FieldOccurrence →₀ ℂ) :=
  (Pi.basisFun ℂ (Fin (2*n))).constr ℂ
    (fun j => Finsupp.single (firstTreeWindowOutput sites n j) 1)

/-- The increasing tuple of finite output indices for one basis support. -/
@[expose] noncomputable def initialEndpoint_windowTuple
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (U : Finset (Fin (2*n))) :
    Fin U.card → FieldOccurrence :=
  firstTreeWindowOutput sites n ∘ U.orderEmbOfFin rfl

/-- The tuple used to transport a finite monomial has its actual support. -/
theorem initialEndpoint_windowTuple_support
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (U : Finset (Fin (2*n))) :
    Finset.univ.image (initialEndpoint_windowTuple sites n U) =
      U.image (firstTreeWindowOutput sites n) := by
  rw [initialEndpoint_windowTuple, ← Finset.image_image]
  congr 1
  exact Finset.image_orderEmbOfFin_univ U rfl

/-- Exact transport of every finite monomial. The coordinate sign is the
one multiplying the actual word after embedding the first-step outputs. -/
theorem initialEndpoint_windowMonomial
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (U : Finset (Fin (2*n))) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n) (monomialBasis n U) =
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U) •
        initialEndpoint_exteriorBasis (U.image (firstTreeWindowOutput sites n)) := by
  have hv : Function.Injective (initialEndpoint_windowTuple sites n U) :=
    (firstTreeWindowOutput_injective sites n).comp (U.orderEmbOfFin rfl).injective
  rw [← initialEndpoint_windowTuple_support sites n U,
    ← initialEndpoint_word_eq_signedBasis _ hv]
  rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.map_apply_ιMulti]
  unfold initialEndpoint_word
  congr 1
  funext i
  have he : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (rfl : U.card = U.card)) = U.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (rfl : U.card = U.card)) _).mp ⟨j,rfl⟩
  dsimp only [Function.comp_apply, initialEndpoint_windowTuple]
  rw [he]
  change (initialEndpoint_windowGeneratorMap sites n)
      ((Pi.basisFun ℂ (Fin (2*n))) _) = _
  rw [initialEndpoint_windowGeneratorMap, Module.Basis.constr_basis]
  rfl

/-- The full finite-window interaction, with its actual complex
coefficients, equals the signed physical occurrence expansion. -/
theorem initialEndpoint_windowInteraction
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (z : Algebra n) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n) z =
      ∑ U : Finset (Fin (2*n)),
        ((monomialBasis n).repr z U *
          initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U)) •
            initialEndpoint_exteriorBasis (U.image (firstTreeWindowOutput sites n)) := by
  conv_lhs => rw [← (monomialBasis n).sum_repr z]
  simp only [map_sum, map_smul, initialEndpoint_windowMonomial, smul_smul]

/-- Exterior transport changes the magnitude of no actual finite-window
coefficient, including the scalar and all coincident-site monomials. -/
theorem initialEndpoint_windowCoefficient_norm
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (z : Algebra n)
    (U : Finset (Fin (2*n))) :
    ‖(monomialBasis n).repr z U *
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U)‖ =
        ‖(monomialBasis n).repr z U‖ := by
  have hv : Function.Injective (initialEndpoint_windowTuple sites n U) :=
    (firstTreeWindowOutput_injective sites n).comp (U.orderEmbOfFin rfl).injective
  obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hv
  rw [norm_mul, hσ]
  have hs : ‖(σ.sign : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hs, mul_one]

/-- Apply the exterior transport to the actual connected first-step
summand. This retains the cumulant coefficient and the finite output
basis used by `firstSourceGlobalWindowCoefficient`, without replacing it
by a candidate interaction satisfying only the same absolute bound. -/
theorem initialEndpoint_firstStepWindowInteraction
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (n : ℕ) (i : FirstTreeInputTupleIndex P) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n)
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
        (firstTreeWindowSite sites n) i) =
      ∑ U : Finset (Fin (2*n)),
        ((monomialBasis n).repr
          (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
            (firstTreeWindowSite sites n) i) U *
          initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U)) •
            initialEndpoint_exteriorBasis (U.image (firstTreeWindowOutput sites n)) :=
  initialEndpoint_windowInteraction sites n _

end TiltedIsing.Impl.RG

/-!
## Statements — internal endpoint conversion helpers

These are internal ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. None is the source-facing endpoint-verification node.
All coefficient expressions in these statements retain their actual
first-step definitions; no arbitrary activity replaces a coefficient.
The statements below are verbatim, with the ambient instance
`[LinearOrder FieldOccurrence]` where it occurs in the declaration.

### initialEndpoint_word_eq_signedBasis

```lean
theorem initialEndpoint_word_eq_signedBasis {n : ℕ}
    (v : Fin n → FieldOccurrence) (hv : Function.Injective v) :
    initialEndpoint_word v = initialEndpoint_orderingSign v •
      initialEndpoint_exteriorBasis (Finset.univ.image v)
```

### initialEndpoint_windowTuple_support

```lean
theorem initialEndpoint_windowTuple_support
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (U : Finset (Fin (2*n))) :
    Finset.univ.image (initialEndpoint_windowTuple sites n U) =
      U.image (firstTreeWindowOutput sites n)
```

### initialEndpoint_windowMonomial

```lean
theorem initialEndpoint_windowMonomial
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (U : Finset (Fin (2*n))) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n) (monomialBasis n U) =
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U) •
        initialEndpoint_exteriorBasis (U.image (firstTreeWindowOutput sites n))
```

### initialEndpoint_windowInteraction

```lean
theorem initialEndpoint_windowInteraction
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (z : Algebra n) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n) z =
      ∑ U : Finset (Fin (2*n)),
        ((monomialBasis n).repr z U *
          initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U)) •
            initialEndpoint_exteriorBasis (U.image (firstTreeWindowOutput sites n))
```

### initialEndpoint_windowCoefficient_norm

```lean
theorem initialEndpoint_windowCoefficient_norm
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ) (z : Algebra n)
    (U : Finset (Fin (2*n))) :
    ‖(monomialBasis n).repr z U *
      initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U)‖ =
        ‖(monomialBasis n).repr z U‖
```

### initialEndpoint_firstStepWindowInteraction

```lean
theorem initialEndpoint_firstStepWindowInteraction
    {P : Type*} (input : P → FirstSourceCombinedInput) (coefficient : P → ℂ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (sites : ℕ ≃ (ℤ × ℤ))
    (n : ℕ) (i : FirstTreeInputTupleIndex P) :
    ExteriorAlgebra.map (initialEndpoint_windowGeneratorMap sites n)
      (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
        (firstTreeWindowSite sites n) i) =
      ∑ U : Finset (Fin (2*n)),
        ((monomialBasis n).repr
          (firstSourceCombinedSeriesTerm input coefficient L T D ζ radius c
            (firstTreeWindowSite sites n) i) U *
          initialEndpoint_orderingSign (initialEndpoint_windowTuple sites n U)) •
            initialEndpoint_exteriorBasis (U.image (firstTreeWindowOutput sites n))
```

Clause correspondence:

- Ordered expansion: `initialEndpoint_fermiKernel` keeps the
  alternating support coefficient and the full unit Fermi phase.
- First-step identification: `firstSourceCombinedSeriesTerm`,
  `firstBulkFiniteWindowEffectiveKernel` and `firstSourceEffectiveKernel`
  are the actual coefficients, rather than independent witnesses.
- Root and flavor sums: the rooted spatial estimate retains
  every label, root supremum, and positive spatial weight.
- Factorials: `Nat.factorial` is the exact presentation multiplicity;
  `initialEndpoint_factorialRatio_le` pays its remaining linear factor.
- Fixed degree reserve (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): `4 / ε.val ≤ c.val` is an internal
  conversion condition, supplied by choosing the degree weight first.
- Spatial reserve (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]): `hmargin`, `hη` and `hs₁` express the
  strictly unused exponential rate; `initialEndpoint_spatialChoices`
  supplies positive numerical choices, before β.
- Small initial endpoint norm: `initialEndpoint_norm_le` has explicit
  factor `16 * (1 + 4 / η^2 + 24 / η^4) / s^2`, independent of degree,
  range and temperature; the first-step helpers instantiate its K.
- Quantifier order: u,d,b,L,T,a,R,C,c₁ and any spatial choices all occur
  before `∀ᶠ β`; bounds are uniform in ξ,Q,twist and output enumeration.
- Vanishing budget: `initialEndpoint_budget_tendsto_zero` is the real
  limit of the explicit converted budget as β tends to positive infinity.
- Repeated/coincident marks (Theorem 5.17 [`thm:conditional-renormalized-trees`]): `FirstBulkSourceMultiIndex`
  retains multiplicities and its original Taylor convention. The
  geometric support is `firstBulkSourceMarkedSupport`; no distinctness
  premise is imposed on the marks or their locations.
- Source moments: `initialEndpoint_sourceMomentNorm` uses the actual
  marked-support tree length and keeps a strictly positive exponent.
  `initialEndpoint_sourceMarkedMoments_of_externalInputs` instantiates
  this bound on the actual first-step Taylor kernel.
- One first-step witness: `initialEndpoint_jointBounds_of_externalInputs`
  uses the same L,T,D,a,R,C,c₁ for the infinite-support zero-source lift,
  every source radius, every marked multi-index, and every moment order.
- Free source, Theorem 5.17 [`thm:conditional-renormalized-trees`]: `initialEndpoint_freeSource_le` has a fixed
  coefficient multiplying ρ, with no β parameter or decay claim.
- External hypotheses: helpers ending `_of_externalInputs`
  use only the inputs explicitly listed in their statements;
  the joint helper uses the honeycomb-parity, weighted-bulk and free-liquid inputs. No GMT estimate is a premise.
- Remaining physical-class construction and localization are separate
  internal obligations. These statements do not assert their completion.
-/
