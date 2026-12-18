-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalWick
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # Conjugation, homogeneous rescaling, and vacuum normalization

The scalar-normalized logarithm in (6.46) commutes with (B.1),
including on its totalized domain. Hence the only non-Gaussian
equivariance obligations in the step concern the actual local jets. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped ExteriorAlgebra

private theorem scalarPart_conjugateExterior {m : ℕ} (f : Gen m →ₛₗ[starRingEnd ℂ] Gen m)
    (U : Alg m) :
    scalarPart (conjugateExterior f U) = star (scalarPart U) := by
  simp only [TwoBlock.scalarPart_apply]
  induction U using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [conjugateExterior_algebraMap,
      ExteriorAlgebra.algebraMap_leftInverse (Gen m) (star c),
      ExteriorAlgebra.algebraMap_leftInverse (Gen m) c]
  | ι x =>
    rw [conjugateExterior_ι]
    simp [ExteriorAlgebra.algebraMapInv]
  | mul U V hu hv => simp only [map_mul, hu, hv, star_mul, mul_comm]
  | add U V hu hv => simp only [map_add, hu, hv, star_add]

theorem conjugateExterior_expTrunc {m : ℕ} (f : Gen m →ₛₗ[starRingEnd ℂ] Gen m) (U : Alg m) :
    conjugateExterior f (expTrunc U) = expTrunc (conjugateExterior f U) := by
  simp only [expTrunc, map_sum, conjugateExterior_smul, star_inv₀, star_natCast, map_pow]

theorem conjugateExterior_logNormalized {m : ℕ}
    (f : Gen m →ₛₗ[starRingEnd ℂ] Gen m) (U : Alg m) :
    conjugateExterior f (logNormalized U) = logNormalized (conjugateExterior f U) := by
  simp only [logNormalized, map_sum, conjugateExterior_smul, star_div₀, star_pow, star_neg,
    star_one, star_natCast, map_pow, map_sub, map_one, star_inv₀, scalarPart_conjugateExterior]

theorem conjugateExterior_rescaleEven {m : ℕ} (f : Gen m →ₛₗ[starRingEnd ℂ] Gen m)
    (c : ℂ) (U : Alg m) :
    conjugateExterior f (rescaleEven c U) =
      rescaleEven (star c) (conjugateExterior f U) := by
  let F : Alg m →ₛₗ[starRingEnd ℂ] Alg m :=
    { __ := (conjugateExterior f).toAddMonoidHom
      map_smul' := conjugateExterior_smul f }
  change (F ∘ₛₗ rescaleEven c) U = (rescaleEven (star c) ∘ₛₗ F) U
  apply LinearMap.congr_fun
  refine (basis m).ext fun S => ?_
  simp only [LinearMap.comp_apply]
  have h : conjugateExterior f (basis m S) ∈ ⋀[ℂ]^S.card (Gen m) := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [basis_eq_ιMulti_self, conjugateExterior_ιMulti]
    exact Set.mem_range_self _
  change conjugateExterior f (rescaleEven c (basis m S)) =
    rescaleEven (star c) (conjugateExterior f (basis m S))
  rw [rescaleEven_of_degree _ _ h, rescaleEven, Module.Basis.constr_basis,
    conjugateExterior_smul, star_pow]

/-- In (6.46)–(6.52), conjugation and horizontal reflection pass through
the full signed integration and normalization once the extracted
ratio and the subtracted kinetic polynomial intertwine that reflection. -/
theorem horizontalReflect_connectedStep_of_localization (n j : ℕ) (V : Alg (pairCount n))
    (hRatio : ratio n (horizontalReflect n V) = star (ratio n V))
    (hKin : kineticPotential n (horizontalReflect n V) =
      horizontalReflect n (kineticPotential n V)) :
    horizontalReflect n (connectedStep n j V) =
      connectedStep n j (horizontalReflect n V) := by
  have hprep : horizontalReflect n (preparedPotential n V) =
      preparedPotential n (horizontalReflect n V) := by
    unfold preparedPotential
    rw [hRatio, hKin]
    simp only [horizontalReflect, conjugateExterior_rescaleEven, map_sub,
      star_inv₀, star_add, star_one]
  have hExp (U : Alg (pairCount n)) : horizontalReflect n (expTrunc U) =
      expTrunc (horizontalReflect n U) := conjugateExterior_expTrunc _ _
  have hLog (U : Alg (pairCount n)) : horizontalReflect n (logNormalized U) =
      logNormalized (horizontalReflect n U) := conjugateExterior_logNormalized _ _
  simp only [connectedStep, shellIntegral, hLog, horizontalReflect_majoranaPartialWick,
    hExp, ← horizontalReflect_substitute, hprep, hRatio]

end TiltedIsing.Impl.Reference.GMT17Native
