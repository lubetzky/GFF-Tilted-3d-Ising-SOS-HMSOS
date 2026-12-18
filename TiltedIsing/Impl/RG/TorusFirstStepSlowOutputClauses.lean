-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.DiracParitySuccessiveMoments
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # The slow output of the torus first integration

The slow field space in Theorem 5.15 [`thm:torus-first-step`] is the positive-cutoff
mode algebra of the actual convolution. The convolution of the
insertion is defined before the unnormalized slow Gaussian integral.
-/

public section
open Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann
open scoped FirstSourceGaussianBanach

/-- Number of site pairs in the actual finite Berezin algebra. -/
noncomputable abbrev torusFirstStepSiteCount (T : RGTorusShape) :=
  Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)

/-- Number of slow mode pairs on the same cutoff used in the fast expectation. -/
noncomputable abbrev torusFirstStepSlowCount (T : RGTorusShape) (D : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) :=
  Fintype.card (FirstStepConvolutionSlow (torusFirstStepConvolutionCutoff T D y))

/-- The actual normalized fast expectation after the field split.
Its codomain still contains the slow modes at which the symbol vanishes. -/
@[expose] noncomputable def torusFirstStepSlowExpectation
    (T : RGTorusShape) (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Algebra (torusFirstStepSiteCount T) →ₗ[ℂ] Algebra (torusFirstStepSlowCount T D y) :=
  let χ := torusFirstStepConvolutionCutoff T D y
  let μ := torusFirstStepConvolutionSymbol T D y
  (firstStepGaussianConvolutionPartial _ _ (firstStepConvolutionFastCovariance μ χ)).comp
    (firstStepConvolutionSubstitution χ).toLinearMap

/-- The fast convolution is normalized even when a retained mode has
zero quadratic coefficient. -/
theorem torusFirstStepSlowExpectation_one
    (T : RGTorusShape) (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    torusFirstStepSlowExpectation T D y 1 = 1 := by
  simp only [torusFirstStepSlowExpectation, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_one, firstStepGaussianConvolutionPartial_one]

/-- The signed connected term with its cumulant sign and factorial.
The argument is the exact Fourier transform of the full insertion,
including the free edge source and the connected patterns. -/
@[expose] noncomputable def torusFirstStepSlowConnectedTerm
    (T : RGTorusShape) (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (F : Algebra (torusFirstStepSiteCount T)) (r : ℕ) :
    Algebra (torusFirstStepSlowCount T D y) :=
  diracLogMomentCoefficient (fun m => torusFirstStepSlowExpectation T D y (F^m)) r

/-- Restrict site generators to the actual slow field space. Each colour
is Fourier transformed by the site-to-mode map and then retains just
the modes with positive cutoff. -/
@[expose] noncomputable def torusFirstStepRestrictSlow
    (T : RGTorusShape) (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Algebra (torusFirstStepSiteCount T) →ₐ[ℂ] Algebra (torusFirstStepSlowCount T D y) :=
  let index := (Fintype.equivFin (FirstStepConvolutionSlow
    (torusFirstStepConvolutionCutoff T D y))).symm
  let P := firstStepGaussianLinearGeneratorMap
    (fun (i : Fin (torusFirstStepSiteCount T)) j => if (index j).val = i then 1 else 0)
    (fun (i : Fin (torusFirstStepSiteCount T)) j => if (index j).val = i then 1 else 0)
  ExteriorAlgebra.map (P.comp (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap)

/-- Coordinate of a physical site occurrence in the fixed exterior basis. -/
@[expose] noncomputable def torusFirstStepSupportVertex (T : RGTorusShape)
    (i : Fin (2 * torusFirstStepSiteCount T)) :
    QuotientHexVertex (rgPeriodLattice T.basis) :=
  let n := torusFirstStepSiteCount T
  if h : i.val < n then (rgBerezinCoordinateIndex T ⟨i.val, h⟩, true)
  else (rgBerezinCoordinateIndex T ⟨i.val - n, by change i.val - n < n; have := i.isLt; change i.val < 2*n at this; omega⟩, false)

/-- The actual first-step output identity on the slow field space,
with the signed expansion exhibited order by order. The representatives
are in the exterior site basis so they can also be measured spatially. -/
@[expose] noncomputable def TorusFirstStepSlowOutputClauses
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (C : ℂ)
    (V : Algebra (torusFirstStepSlowCount T D y)) : Prop :=
  let n := torusFirstStepSlowCount T D y
  let S := torusFirstStepRestrictSlow T D y
  let U := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    (torusFirstStepRGInsertion F β ξ T hT D.weights y A)
  (∀ r, S (terms r) = torusFirstStepSlowConnectedTerm T D y U r) ∧
  (∀ u : Finset (Fin (2 * torusFirstStepSiteCount T)),
    Summable (fun r => ‖(monomialBasis _).coord u (terms r)‖)) ∧
  (∀ u : Finset (Fin (2 * n)),
    HasSum (fun r => (monomialBasis n).coord u (S (terms r)))
      ((monomialBasis n).coord u (C • 1 + V))) ∧
  grassmannScalarPart n V = 0 ∧ GrassmannEven V ∧
  torusFirstStepSlowExpectation T D y (torusFirstStepConvolutionInsertion F β ξ T hT D y A) =
    Complex.exp C • IsNilpotent.exp V

/-- The slow-field identity yields the original finite Berezin generating
function with the two scalar factors kept explicitly. -/
theorem torusFirstStep_berezin_of_slowOutputClauses
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (hT : T ∈ F.tori)
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) (terms : ℕ → Algebra (torusFirstStepSiteCount T))
    (C : ℂ) (V : Algebra (torusFirstStepSlowCount T D y))
    (h : TorusFirstStepSlowOutputClauses F β ξ hT D y A terms C V) :
    let χ := torusFirstStepConvolutionCutoff T D y
    let μ := torusFirstStepConvolutionSymbol T D y
    let k := torusFirstStepSlowCount T D y
    rgBerezin F β hβ ξ hξ T hT D.weights y hy A =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ * firstStepConvolutionNormalization μ χ) *
      berezin k ((Complex.exp C • IsNilpotent.exp V) *
        bilinearExp k (firstStepConvolutionSlowKernel μ χ)) := by
  dsimp only
  have he := torusFirstStep_singularTwist_iteratedBerezin F β hβ ξ hξ T hT D y hy hy₁ hy₂ A
  have hc := h.2.2.2.2.2
  change firstStepGaussianConvolutionPartial _ _ _
    (firstStepConvolutionSubstitution _ (torusFirstStepConvolutionInsertion F β ξ T hT D y A)) = _ at hc
  exact he.trans (by rw [hc])

/-- Two spatial expansions of the actual first integration agree in
the signed slow coefficients. This comparison keeps the vacuum
coefficient and every Grassmann coefficient in its original order. -/
theorem torusFirstStepSlowOutput_unique_of_clauses
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (terms terms' : ℕ → Algebra (torusFirstStepSiteCount T)) (C C' : ℂ)
    (V V' : Algebra (torusFirstStepSlowCount T D y))
    (h : TorusFirstStepSlowOutputClauses F β ξ hT D y A terms C V)
    (h' : TorusFirstStepSlowOutputClauses F β ξ hT D y A terms' C' V') :
    C = C' ∧ V = V' := by
  let n := torusFirstStepSlowCount T D y
  have he : C • (1 : Algebra n) + V = C' • (1 : Algebra n) + V' := by
    apply (monomialBasis n).ext_elem
    intro u
    change (monomialBasis n).coord u (C • 1 + V) =
      (monomialBasis n).coord u (C' • 1 + V')
    have hs : (fun r => (monomialBasis n).coord u
        (torusFirstStepRestrictSlow T D y (terms r))) =
      (fun r => (monomialBasis n).coord u
        (torusFirstStepRestrictSlow T D y (terms' r))) := by
      funext r
      rw [h.1 r, h'.1 r]
    apply HasSum.unique (h.2.2.1 u)
    rw [hs]
    exact h'.2.2.1 u
  have hscalar := congrArg (grassmannScalarPart n) he
  have hc (z : ℂ) (U : Algebra n) (hU : grassmannScalarPart n U = 0) :
      grassmannScalarPart n (z • 1 + U) = z := by
    rw [map_add, map_smul, hU, add_zero]
    simp [grassmannScalarPart, ← monomialBasis_empty n]
  rw [hc C V h.2.2.2.1, hc C' V' h'.2.2.2.1] at hscalar
  exact ⟨hscalar, add_left_cancel (by simpa only [hscalar] using he)⟩

end TiltedIsing.Impl.RG

/-!
## Statement, Theorem 5.15 [`thm:torus-first-step`]

```lean
@[expose] noncomputable def TorusFirstStepSlowOutputClauses
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (C : ℂ)
    (V : Algebra (torusFirstStepSlowCount T D y)) : Prop :=
  let n := torusFirstStepSlowCount T D y
  let S := torusFirstStepRestrictSlow T D y
  let U := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
    (torusFirstStepRGInsertion F β ξ T hT D.weights y A)
  (∀ r, S (terms r) = torusFirstStepSlowConnectedTerm T D y U r) ∧
  (∀ u : Finset (Fin (2 * torusFirstStepSiteCount T)),
    Summable (fun r => ‖(monomialBasis _).coord u (terms r)‖)) ∧
  (∀ u : Finset (Fin (2 * n)),
    HasSum (fun r => (monomialBasis n).coord u (S (terms r)))
      ((monomialBasis n).coord u (C • 1 + V))) ∧
  grassmannScalarPart n V = 0 ∧ GrassmannEven V ∧
  torusFirstStepSlowExpectation T D y (torusFirstStepConvolutionInsertion F β ξ T hT D y A) =
    Complex.exp C • IsNilpotent.exp V
```

* The fixed cutoff `D` determines both the fast expectation and the
  positive-cutoff slow mode algebra, including zero-symbol modes.
* `U` is the Fourier image of the original perturbed Berezin exponent
  relative to its zero-source Gaussian part.
* The order-`r` equation identifies each signed site term on the same slow
  field space. The coefficient sum names the generated scalar and
  the even effective interaction with zero vacuum coefficient.
* The exponential identity uses the normalized fast expectation.
  `torusFirstStep_berezin_of_slowOutputClauses` retains the free
  normalization in front of the unnormalized slow integral.
-/
