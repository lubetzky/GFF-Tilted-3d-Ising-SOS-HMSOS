-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedCompensation
public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import Mathlib.Tactic

/-! # Positive duality for the compensated ultraviolet shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped ComplexConjugate FirstSourceGaussianBanach

private theorem lastMode_externalMoment_dual {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (X : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C
      (ExteriorAlgebra.map ((firstBulkDualGeneratorMap n).prodMap (firstBulkDualGeneratorMap d)) X) =
    ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
      (externalCovarianceFunctional C.transpose X) := by
  have h : (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map ((firstBulkDualGeneratorMap n).prodMap
        (firstBulkDualGeneratorMap d))).toLinearMap =
      (ExteriorAlgebra.map (firstBulkDualGeneratorMap d)).toLinearMap.comp
        (externalCovarianceFunctional C.transpose) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r, s, k, b, w, e, _, _, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, gaussianExternalWord, map_mul,
      diracProdMap_inl, diracProdMap_inr, externalCovarianceFunctional_separated, map_smul,
      firstBulkGaussian_dual]
  exact LinearMap.congr_fun h X

set_option backward.isDefEq.respectTransparency false in
/-- The signed colour exchange transposes the covariance of the bare
shell and preserves the sign of the diagonal compensating form. The
identity is on the surviving exterior algebra, including any marked
insertion (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastMode_ultravioletDualShellMoment {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W Q : Algebra d) (a : Fin d → ℂ) :
    let dual := ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
    let B := bilinearForm d (Matrix.diagonal a)
    finiteVolumeShellMoment C LinearMap.id LinearMap.id
      (NormedSpace.exp (dual W + B) * dual Q) =
    dual (finiteVolumeShellMoment C.transpose LinearMap.id LinearMap.id
      (NormedSpace.exp (W + B) * Q)) := by
  classical
  intro dual B
  have hdiag : B = ∑ i, a i • pair i i := by
    simp [B, bilinearForm, Matrix.diagonal_apply, ite_smul]
  have hB : dual B = B := by
    simp only [hdiag, map_sum, map_smul, dual, firstBulkDualGeneratorMap_pair]
  have hexp (F : Algebra d) : dual (NormedSpace.exp F) = NormedSpace.exp (dual F) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) dual dual.toLinearMap.continuous_of_finiteDimensional F
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top F 0)
  have hmoment (F : Algebra d) :
      finiteVolumeShellMoment C LinearMap.id LinearMap.id (dual F) =
        dual (finiteVolumeShellMoment C.transpose LinearMap.id LinearMap.id F) := by
    unfold finiteVolumeShellMoment
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← lastMode_externalMoment_dual,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    congr 3
  rw [← hB, ← map_add, ← hexp, ← map_mul, hmoment, hB]

end TiltedIsing.Impl.Transfer
