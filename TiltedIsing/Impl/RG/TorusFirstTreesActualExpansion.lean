-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualConvolution
public import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertion
public import TiltedIsing.Impl.Grassmann.ExpAdd
import Mathlib.Tactic

/-! # Actual torus first-integration pattern expansion

This module expands the actual fast-reduced Berezin polynomial into the finite family of
orientation-labelled quotient-torus patterns. The source variation remains an explicit
Grassmann factor, so source insertions are retained without changing the node carrier
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- The actual free-source variation from the zero-source quadratic reference. -/
@[expose] noncomputable def torusFirstTreesSourceVariation
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  rgBerezinFreeSource T w y A - rgBerezinFreeSource T w y (fun _ => 0)

/-- One actual reduced interaction node: the source variation, one labelled pattern-family
activity, the site-to-mode and mode-ordering maps, the Gaussian kernel, and the fast Berezin
partial are all retained. -/
@[expose] noncomputable def torusFirstTreesReducedNode
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    {m k : ℕ}
    (h : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = m + k)
    (e : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (C : Finset (RGTorusPattern T)) : Algebra k :=
  firstStepFastBerezinPartial m k
    ((LinearEquiv.cast (R := ℂ) (M := fun n : ℕ => Algebra n) h).toLinearMap
      (ExteriorAlgebra.map e.toLinearMap
        (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
          (IsNilpotent.exp (torusFirstTreesSourceVariation w y A) *
            rgInsertedPatternFamilyTerm D β ξ hT w y A C *
              bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
                (rgBerezinTorusKernel w y)))))

/-- The source variation commutes with the connected-pattern potential because it is a sum of
the actual edge-pair terms, each of which is central in the exterior algebra. -/
private theorem torusFirstTreesSourceVariation_commute
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    Commute (torusFirstTreesSourceVariation w y A)
      (rgBerezinPatternPotential D β ξ T hT w y A) := by
  rw [torusFirstTreesSourceVariation, rgBerezinFreeSource_sub_zero]
  apply Commute.sum_left
  intro e he
  change Commute
    ((rgBerezinEdgeCoefficient T w y e * (Complex.exp (A e) - 1)) •
      pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
        ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)) _
  exact (pair_commute _ _ _).smul_left _

/-- The actual RG insertion exponential separates into its free-source variation and the
finite sum over all labelled torus-pattern families. -/
theorem torusFirstStep_actualPatternFamily_expansion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) =
      IsNilpotent.exp (torusFirstTreesSourceVariation w y A) *
        ∑ C : Finset (RGTorusPattern T),
          rgInsertedPatternFamilyTerm D β ξ hT w y A C := by
  let Δ := torusFirstTreesSourceVariation w y A
  let P := rgBerezinPatternPotential D β ξ T hT w y A
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hΔeven : GrassmannEven Δ := by
    intro s hs
    have hA := rgBerezinFreeSource_even_scalar (T := T) w y A
    have h0 := rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)
    dsimp [Δ, torusFirstTreesSourceVariation]
    rw [map_sub]
    have hA' : (monomialBasis n).repr (rgBerezinFreeSource T w y A) s = 0 :=
      hA.1 s hs
    have h0' : (monomialBasis n).repr
        (rgBerezinFreeSource T w y (fun _ => 0)) s = 0 := h0.1 s hs
    change (monomialBasis n).repr (rgBerezinFreeSource T w y A) s -
      (monomialBasis n).repr (rgBerezinFreeSource T w y (fun _ => 0)) s = 0
    rw [hA', h0']
    simp
  have hΔscalar : grassmannScalarPart n Δ = 0 := by
    have hA := rgBerezinFreeSource_even_scalar (T := T) w y A
    have h0 := rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)
    change grassmannScalarPart n
      (rgBerezinFreeSource T w y A - rgBerezinFreeSource T w y (fun _ => 0)) = 0
    rw [map_sub, hA.2, h0.2]
    simp
  have hP : GrassmannEven P ∧ grassmannScalarPart n P = 0 := by
    constructor
    · unfold P rgBerezinPatternPotential
      exact GrassmannEven.finset_sum Finset.univ _ (by
        intro Q hQ
        exact (rgBerezinPatternTerm_even_scalar D β ξ hT w y A Q).1)
    · unfold P rgBerezinPatternPotential
      exact grassmannScalarPart_finset_sum_eq_zero Finset.univ _ (by
        intro Q hQ
        exact (rgBerezinPatternTerm_even_scalar D β ξ hT w y A Q).2)
  have hsplit : torusFirstStepRGInsertion D β ξ T hT w y A = Δ + P := by
    dsimp [Δ, P, torusFirstTreesSourceVariation, torusFirstStepRGInsertion]
    abel
  have hExp := grassmannExp_add_of_commute Δ P hΔeven hΔscalar hP.1 hP.2
    (torusFirstTreesSourceVariation_commute D β ξ hT w y A)
  have hExp' : IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) =
      IsNilpotent.exp Δ * IsNilpotent.exp P := by
    calc
      IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) =
          IsNilpotent.exp (Δ + P) := by rw [hsplit]
      _ = grassmannExp (Δ + P) (GrassmannEven.add hΔeven hP.1)
          (grassmannScalarPart_add_eq_zero hΔscalar hP.2) :=
            (grassmannExp_eq_nilpotent_exp _ _ _).symm
      _ = grassmannExp Δ hΔeven hΔscalar * grassmannExp P hP.1 hP.2 := hExp
      _ = IsNilpotent.exp Δ * IsNilpotent.exp P := by
        rw [grassmannExp_eq_nilpotent_exp Δ hΔeven hΔscalar,
          grassmannExp_eq_nilpotent_exp P hP.1 hP.2]
  rw [hExp', rgBerezinPatternPotential_eq_family_sum]

/-- The actual fast-reduced polynomial is the finite sum of the actual torus pattern-family
nodes, with no determinant division and with the zero-mode slow Berezin integral unnormalized. -/
theorem torusFirstStep_actualReducedPolynomial_eq_patternNodes
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    {m k : ℕ}
    (h : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = m + k)
    (e : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    firstStepFastBerezinPartial m k
      ((LinearEquiv.cast (R := ℂ) (M := fun n : ℕ => Algebra n) h).toLinearMap
        (ExteriorAlgebra.map e.toLinearMap
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
              bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
                (rgBerezinTorusKernel w y))))) =
      ∑ C : Finset (RGTorusPattern T),
        torusFirstTreesReducedNode D β ξ hT w y A h e C := by
  rw [torusFirstStep_actualPatternFamily_expansion]
  simp only [map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C hC
  unfold torusFirstTreesReducedNode
  apply congrArg (firstStepFastBerezinPartial m k)
  symm
  calc
    (LinearEquiv.cast (R := ℂ) (M := fun n : ℕ => Algebra n) h).toLinearMap
        (ExteriorAlgebra.map e.toLinearMap
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (IsNilpotent.exp (torusFirstTreesSourceVariation w y A) *
              rgInsertedPatternFamilyTerm D β ξ hT w y A C *
                bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
                  (rgBerezinTorusKernel w y)))) =
      (LinearEquiv.cast (R := ℂ) (M := fun n : ℕ => Algebra n) h).toLinearMap
        (ExteriorAlgebra.map e.toLinearMap
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (IsNilpotent.exp (torusFirstTreesSourceVariation w y A))) *
        ExteriorAlgebra.map e.toLinearMap
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (rgInsertedPatternFamilyTerm D β ξ hT w y A C)) *
        ExteriorAlgebra.map e.toLinearMap
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
              (rgBerezinTorusKernel w y)))) := by
        simp only [map_mul]

/-- The actual `rgBerezin` on the quotient torus is the sum of its actual pattern-family
activities, with the cutoff-selected fast modes integrated first and the slow Berezin integral
left unnormalized. Both Fourier/mode-ordering Jacobians are explicit. -/
theorem torusFirstStep_actual_rgBerezin_patternFamily_convolution
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      ∑ C' : Finset (RGTorusPattern T),
        berezin (torusFirstStepActualSlowModeCount (T := T) C y)
          (torusFirstTreesReducedNode D β ξ hT C.weights y A
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm
            (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y) C') := by
  let m := torusFirstStepActualFastModeCount (T := T) C y
  let k := torusFirstStepActualSlowModeCount (T := T) C y
  let h := (torusFirstStepActualModeSplitCardEq (T := T) C y).symm
  let e := torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y
  have hconv := torusFirstStep_rgBerezin_actual_cutoffMode_convolution
    D β hβ ξ hξ T hT C y hy A
  have hfamily := torusFirstStep_actualReducedPolynomial_eq_patternNodes
    D β ξ hT C.weights y A h e
  calc
    _ = berezin k (firstStepFastBerezinPartial m k
        ((LinearEquiv.cast (R := ℂ) (M := fun n : ℕ => Algebra n) h).toLinearMap
          (ExteriorAlgebra.map e.toLinearMap
            (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
              (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT C.weights y A) *
                bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
                  (rgBerezinTorusKernel C.weights y)))))) := by
          simpa [m, k, h, e] using hconv
    _ = ∑ C' : Finset (RGTorusPattern T),
        berezin k (torusFirstTreesReducedNode D β ξ hT C.weights y A h e C') := by
          rw [hfamily, map_sum]
    _ = _ := by rfl

/-! ## Statements

### Actual pattern-family expansion

Lean statement (verbatim):

```lean
theorem torusFirstStep_actualPatternFamily_expansion
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ) :
    IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) =
      IsNilpotent.exp (torusFirstTreesSourceVariation w y A) *
        ∑ C : Finset (RGTorusPattern T),
          rgInsertedPatternFamilyTerm D β ξ hT w y A C
```

- RG parameters and admissible torus: `D`, `β`, `ξ`, and `hT` occur in the insertion and family terms.
- Liquid weights, twist, and source: `w`, `y`, and `A` occur in both the actual source variation and each labelled pattern activity.
- Conclusion: the actual insertion exponential equals the source-variation factor times the sum over every finite family of quotient-torus patterns.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; carrier and family expansion from the actual `rgBerezin` definitions.

### Reduced-polynomial expansion

Lean statement (verbatim):

```lean
theorem torusFirstStep_actualReducedPolynomial_eq_patternNodes
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    {m k : ℕ}
    (h : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = m + k)
    (e : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    firstStepFastBerezinPartial m k
      ((LinearEquiv.cast (R := ℂ) (M := fun n : ℕ => Algebra n) h).toLinearMap
        (ExteriorAlgebra.map e.toLinearMap
          (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
            (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
              bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
                (rgBerezinTorusKernel w y))))) =
      ∑ C : Finset (RGTorusPattern T),
        torusFirstTreesReducedNode D β ξ hT w y A h e C
```

- Torus and coefficient parameters: `D`, `β`, `ξ`, and `hT` are the exact source coefficients on `RGTorusPattern T`.
- Source clauses: `w`, `y`, and `A` appear in the actual free-source variation, interaction term, and labelled pattern activities.
- Quantified split and ordering: `h` partitions all quotient modes into `m+k`, and `e` orders that actual mode carrier before the fast partial integral.
- Conclusion: the transformed actual integrand after fast Berezin integration equals the finite sum of actual pattern nodes; the remaining slow polynomial is kept unnormalized.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].

### Actual `rgBerezin` family convolution

Lean statement (verbatim):

```lean
theorem torusFirstStep_actual_rgBerezin_patternFamily_convolution
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (C : FirstIntegrationCutoff) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT C.weights y hy A =
      ∑ C' : Finset (RGTorusPattern T),
        berezin (torusFirstStepActualSlowModeCount (T := T) C y)
          (torusFirstTreesReducedNode D β ξ hT C.weights y A
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm
            (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y) C')
```

- Source coefficients and torus: `D`, `β`, `ξ`, `hβ`, `hξ`, `T`, and `hT` appear in the actual `rgBerezin` integrand.
- Twist and source: `C`, `y`, `hy`, and `A` select the actual shifted-character mode split and source insertion.
- Change-of-variables factors: both actual Grassmann Jacobians are retained explicitly.
- Conclusion: the actual integral is a finite sum over torus pattern families, with the slow Berezin integral left unnormalized after fast integration.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end
