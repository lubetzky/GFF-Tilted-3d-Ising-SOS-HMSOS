-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepQuadraticBridge
public import TiltedIsing.Impl.RG.TorusFirstStepBerezinFubini
import Mathlib.Tactic

/-! # The actual torus `rgBerezin` fast/slow convolution

This composes the source-integrand factorization, the actual site-to-mode Fourier change of
variables, and finite Berezin Fubini (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- Fubini after two endomorphism coordinate changes, when the total carrier is split into
fast and slow blocks. The equality transports the full transformed polynomial to the split
carrier before applying the arbitrary-polynomial Berezin Fubini identity. -/
theorem firstStepBerezin_fubini_after_two_equivs {n m k : ℕ} (h : n = m + k)
    (f e : GeneratorSpace n ≃ₗ[ℂ] GeneratorSpace n) (F : Algebra n) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
      (Pi.basisFun ℂ (Fin (2 * n))) e.toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n)))
        (Pi.basisFun ℂ (Fin (2 * n))) f.toLinearMap).det * berezin n F =
      berezin k (firstStepFastBerezinPartial m k
        (cast (congrArg Algebra h)
          (ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f.toLinearMap F)))) := by
  cases h
  let de := (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * (m + k))))
    (Pi.basisFun ℂ (Fin (2 * (m + k)))) e.toLinearMap).det
  let df := (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * (m + k))))
    (Pi.basisFun ℂ (Fin (2 * (m + k)))) f.toLinearMap).det
  have hF := diracBerezin_map_linear f.toLinearMap F
  have hE := diracBerezin_map_linear e.toLinearMap
    (ExteriorAlgebra.map f.toLinearMap F)
  have hsplit := firstStepFastBerezin_fubini
    (ExteriorAlgebra.map e.toLinearMap (ExteriorAlgebra.map f.toLinearMap F))
  simpa [de, df] using calc
    de * df * berezin (m + k) F = de *
        berezin (m + k) (ExteriorAlgebra.map f.toLinearMap F) := by
          rw [hF]
          ring
    _ = berezin (m + k)
          (ExteriorAlgebra.map e.toLinearMap
            (ExteriorAlgebra.map f.toLinearMap F)) := hE.symm
    _ = berezin k (firstStepFastBerezinPartial m k
          (ExteriorAlgebra.map e.toLinearMap
            (ExteriorAlgebra.map f.toLinearMap F))) := hsplit

/-- The actual `rgBerezin` integral, after its site-to-mode Grassmann change and an endomorphism
that orders the modes into fast and slow blocks, is the iterated fast-then-slow Berezin integral
of the full transformed source and interaction insertion. The two Jacobians are retained
explicitly, so the identity never normalizes by a singular mode or a partition function
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_rgBerezin_actual_fastSlow_convolution
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ)
    {m k : ℕ}
    (h : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = m + k)
    (e : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) ≃ₗ[ℂ]
      GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis)))) e.toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin D β hβ ξ hξ T hT w y hy A =
      berezin k (firstStepFastBerezinPartial m k
        (cast (congrArg Algebra h)
          (ExteriorAlgebra.map e.toLinearMap
            (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
              (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
                bilinearExp (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
                  (rgBerezinTorusKernel w y)))))) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := torusFirstStepActualGrassmannFourierEquiv T y
  let F : Algebra n :=
    IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y A) *
      bilinearExp n (rgBerezinTorusKernel w y)
  have hfactor := torusFirstStep_rgBerezin_actual_freeInteraction_factorization
    D β hβ ξ hξ T hT w y hy A
  have hconv := firstStepBerezin_fubini_after_two_equivs h f e F
  rw [hfactor]
  simpa only [n, f, F] using hconv

/-! ### Auxiliary statement — actual `rgBerezin` convolution

The declaration `torusFirstStep_rgBerezin_actual_fastSlow_convolution` explicitly contains the
actual `rgBerezin` source and interaction insertion, its site-to-mode Fourier equivalence, a
finite split of the complete mode carrier, a mode-ordering endomorphism, both Berezin Jacobians,
and the fast-then-slow integral. The split equality and ordering map are structural parameters
for the finite quotient-character partition used in a cutoff specialization. The algebraic
identity holds for every polynomial insertion. Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end
