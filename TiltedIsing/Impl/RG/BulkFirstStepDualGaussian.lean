-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalFreeGaussian
public import TiltedIsing.Impl.RG.DiracParityColourExchange
import Mathlib.Tactic

/-! # Dual inverse-kernel convention for whole Gaussian insertions

See the proof of Lemma 4.2 [`lem:pattern-algebra`]; the proof of Proposition 5.5 [`prop:fat_pattern`]. The canonical calculation uses white
rows and black columns. Its positive paired insertion is the transpose
of the conventional physical paired insertion. The change below proves
the identification on the entire exterior algebra, not just on minors.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
open scoped FirstSourceGaussianBanach

/-- Signed exchange implementing positive transposition of every
physical pair: black becomes white, white becomes minus black. -/
noncomputable def firstBulkDualGeneratorMap (n : ℕ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  (diracColourExchange n).comp (firstTreeColumnGeneratorMap id (-1 : Matrix (Fin n) (Fin n) ℂ))

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem firstBulkDualGeneratorMap_black {n : ℕ} (i : Fin n) :
    firstBulkDualGeneratorMap n (blackVector i) = whiteVector i := by
  change diracColourExchange n
    (firstTreeColumnGeneratorMap id (-1 : Matrix (Fin n) (Fin n) ℂ) (blackVector i)) = _
  rw [firstTreeColumnGeneratorMap_black]
  exact diracColourExchange_black i

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem firstBulkDualGeneratorMap_white {n : ℕ} (i : Fin n) :
    firstBulkDualGeneratorMap n (whiteVector i) = -blackVector i := by
  change diracColourExchange n
    (firstTreeColumnGeneratorMap id (-1 : Matrix (Fin n) (Fin n) ℂ) (whiteVector i)) = _
  rw [firstTreeColumnGeneratorMap_white]
  simp [Matrix.one_apply,diracColourExchange_black]

/-- The exchange transposes pairs with a positive sign. -/
theorem firstBulkDualGeneratorMap_pair {n : ℕ} (i j : Fin n) :
    ExteriorAlgebra.map (firstBulkDualGeneratorMap n) (pair i j) = pair j i := by
  change ExteriorAlgebra.map (firstBulkDualGeneratorMap n)
    (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector j)) = _
  rw [map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,
    firstBulkDualGeneratorMap_black,firstBulkDualGeneratorMap_white,map_neg,mul_neg,
    generator_anticommute,neg_neg]
  rfl

/-- Positive dual transposition of the actual Gaussian functional, for
every insertion and every covariance, including singular ones. -/
theorem firstBulkGaussian_dual {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional C (ExteriorAlgebra.map (firstBulkDualGeneratorMap n) F) =
      gaussianCovarianceFunctional C.transpose F := by
  have hm : ExteriorAlgebra.map (firstBulkDualGeneratorMap n) F =
      ExteriorAlgebra.map (diracColourExchange n)
        (ExteriorAlgebra.map (firstTreeColumnGeneratorMap id (-1 : Matrix (Fin n) (Fin n) ℂ)) F) := by
    rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
    rfl
  rw [hm,gaussianCovarianceFunctional_colourExchange]
  have he : (Matrix.of (fun i j : Fin n =>
      ∑ k, (-1 : Matrix (Fin n) (Fin n) ℂ) j k * (-C.transpose) i k)) = C.transpose := by
    ext i j
    simp [Matrix.one_apply]
  have h := LinearMap.congr_fun
    (firstTreeColumnFunctional_naturality (-C.transpose) id (-1 : Matrix (Fin n) (Fin n) ℂ)) F
  simpa only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,id_eq,he] using h

set_option backward.isDefEq.respectTransparency false in
/-- The dual convention is compatible with analytic exponentiation.
Thus it applies to the complete source-and-interaction action, rather
than only to its polynomial tests. -/
theorem firstBulkGaussian_dual_exponential {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional C
      (NormedSpace.exp (ExteriorAlgebra.map (firstBulkDualGeneratorMap n) F)) =
      gaussianCovarianceFunctional C.transpose (NormedSpace.exp F) := by
  have hm := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
    (ExteriorAlgebra.map (firstBulkDualGeneratorMap n))
    (ExteriorAlgebra.map (firstBulkDualGeneratorMap n)).toLinearMap.continuous_of_finiteDimensional F (by
      simpa only [NormedSpace.expSeries_radius_eq_top,Metric.mem_eball] using
        (edist_lt_top F (0 : Algebra n)))
  rw [← hm]
  exact firstBulkGaussian_dual C _

end TiltedIsing.Impl.RG
