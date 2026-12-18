-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
public import TiltedIsing.Impl.RG.PropFermionInput
public import TiltedIsing.Impl.RG.DiracParityBerezinChange

import Mathlib.Tactic

/-! # The actual torus Berezin exponent in Fourier-ready form

The zero-source quadratic part of `rgBerezin` is its actual labelled-orbit kernel.  The
edge sources and connected-pattern interaction form a scalar-free even insertion, so the
exponential factors into that actual Gaussian and one polynomial.  This is the finite algebraic
input to the first-step fast/slow operation (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- The actual nonquadratic insertion in `rgBerezin`, measured relative to its zero-source
quadratic term (Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def torusFirstStepRGInsertion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (T : RGTorusShape)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  rgBerezinFreeSource T w y A + rgBerezinPatternPotential D β ξ T hT w y A -
    rgBerezinFreeSource T w y (fun _ => 0)

/-- The actual `rgBerezin` exponent is the zero-source quadratic form plus its insertion, and
the Berezin polynomial factors with the actual matrix `rgBerezinTorusKernel`. This identity is
valid for every edge-source collection and requires no determinant inverse
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_rgBerezin_actual_freeInteraction_factorization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    rgBerezin D β hβ ξ hξ T hT w y hy A =
      berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
          bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
            (rgBerezinTorusKernel w y)) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let K : Matrix (Fin n) (Fin n) ℂ := rgBerezinTorusKernel (T := T) w y
  let B := bilinearForm n K
  let V := rgBerezinFreeSource T w y A +
    rgBerezinPatternPotential D β ξ T hT w y A
  let U := torusFirstStepRGInsertion D β ξ T hT w y A
  have hB : rgBerezinFreeSource T w y (fun _ => 0) = B := by
    change rgBerezinFreeSource T w y (fun _ => 0) =
      bilinearForm n (rgBerezinTorusKernel w y)
    exact rgBerezinFreeSource_eq_bilinearForm w y
  have hsplit : V = B + U := by
    dsimp [V, U, B, torusFirstStepRGInsertion]
    rw [hB]
    abel
  have hV := rgBerezinExponent_even_scalar D β ξ T hT w y A
  have hU : GrassmannEven U ∧ grassmannScalarPart n U = 0 := by
    rcases hV with ⟨hVE, hVS⟩
    have hbase := rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)
    have hUE : GrassmannEven U := by
      intro s hs
      have hsum :
          ((monomialBasis n).repr (rgBerezinFreeSource T w y A)) s +
            ((monomialBasis n).repr
              (rgBerezinPatternPotential D β ξ T hT w y A)) s = 0 := by
        simpa only [map_add, Finsupp.add_apply] using hVE s hs
      dsimp [U, torusFirstStepRGInsertion]
      simp only [map_sub, Finsupp.sub_apply]
      simp only [map_add, Finsupp.add_apply]
      rw [hsum, hbase.1 s hs]
      simp
    have hUS : grassmannScalarPart n U = 0 := by
      dsimp [U, torusFirstStepRGInsertion]
      rw [map_sub, hVS, hbase.2]
      simp
    exact ⟨hUE, hUS⟩
  have hBEven : GrassmannEven B := by
    rw [← hB]
    exact (rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)).1
  have hBScalar : grassmannScalarPart n B = 0 := by
    rw [← hB]
    exact (rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)).2
  have hsplitExp : IsNilpotent.exp V = IsNilpotent.exp U * bilinearExp n K := by
    have hexp := grassmannExp_add_of_commute B U hBEven hBScalar hU.1 hU.2
      (bilinearForm_commute_with_even K U hU.1)
    have hfree : grassmannExp B hBEven hBScalar = bilinearExp n K := by
      rw [grassmannExp_eq_nilpotent_exp]
      rw [IsNilpotent.exp_eq_sum (bilinearForm_pow_eq_zero K)]
      unfold bilinearExp finiteExp
      apply Finset.sum_congr rfl
      intro k hk
      symm
      calc
        ((Nat.factorial k : ℂ)⁻¹) • bilinearForm n K ^ k =
            ((Nat.factorial k : ℚ)⁻¹ : ℂ) • bilinearForm n K ^ k := by
              congr 1
        _ = _ := by rw [← Rat.cast_inv]; exact grassmann_rat_smul _ _
    calc
      IsNilpotent.exp V = grassmannExp (B + U)
          (GrassmannEven.add hBEven hU.1)
          (grassmannScalarPart_add_eq_zero hBScalar hU.2) := by
            rw [hsplit, grassmannExp_eq_nilpotent_exp]
      _ = grassmannExp B hBEven hBScalar * grassmannExp U hU.1 hU.2 := hexp
      _ = bilinearExp n K * IsNilpotent.exp U := by
            rw [hfree, ← grassmannExp_eq_nilpotent_exp U hU.1 hU.2]
      _ = IsNilpotent.exp U * bilinearExp n K :=
            (bilinearExp_commute K (IsNilpotent.exp U)).eq
  unfold rgBerezin
  change berezin n (IsNilpotent.exp V) = _
  rw [hsplitExp]

/-- The actual Berezin integral obeys the linear-change determinant law for its full
nilpotent integrand. For the site-to-mode transform, `f` is the corresponding Grassmann
coordinate map and the determinant is retained as the free Gaussian normalization
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_rgBerezin_linearChange
    {n : ℕ} (f : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (F : Algebra n) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
      (Pi.basisFun ℂ (Fin (2 * n))) f).det * berezin n F =
        berezin n (ExteriorAlgebra.map f F) := by
  exact (diracBerezin_map_linear f F).symm

/-- The determinant change-of-variables law applied to the actual site-to-mode Fourier
equivalence and actual `rgBerezin` integrand. The quadratic factor is the actual labelled-orbit
kernel; the insertion remains the actual source and interaction polynomial. -/
theorem torusFirstStep_rgBerezin_actualFourierChange
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
          (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
            bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
              (rgBerezinTorusKernel w y))) =
      (LinearMap.toMatrix (Pi.basisFun ℂ
        (Fin (2 * Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ
        (Fin (2 * Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
          rgBerezin D β hβ ξ hξ T hT w y hy A := by
  let f := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have hfactor := torusFirstStep_rgBerezin_actual_freeInteraction_factorization
    D β hβ ξ hξ T hT w y hy A
  have hchange := diracBerezin_map_linear f
    (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
      bilinearExp n (rgBerezinTorusKernel w y))
  simpa only [f, n] using hchange.trans (by rw [← hfactor])

/-! ### Actual `rgBerezin` factorization

```lean
theorem torusFirstStep_rgBerezin_actual_freeInteraction_factorization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ) :
    rgBerezin D β hβ ξ hξ T hT w y hy A =
      berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
          bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
            (rgBerezinTorusKernel w y))
```

- Admissible torus data and coefficient ranges: `D`, `β`, `hβ`, `ξ`, `hξ`, `T`, and `hT`.
- Liquid weights and boundary twist: `w`, `y`, and `hy` occur in the actual `rgBerezin` and
  its labelled-orbit matrix kernel.
- Source collection: `A` is arbitrary on the actual geometric edge orbits; it is retained in
  the nonquadratic insertion.
- Conclusion: `rgBerezin` is exactly the unnormalized Berezin integral of the actual zero-source
  Gaussian times the actual source and interaction insertion, with no division.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; graph node
  `thm:torus-first-step#singular-twist`.
```
-/

end TiltedIsing.Impl.RG

end
