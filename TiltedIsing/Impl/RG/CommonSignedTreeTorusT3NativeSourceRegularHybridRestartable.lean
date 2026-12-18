-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Restartability of the hybrid torus flow from summable vacuum orders

Two conditional reductions of `PhysicalT3HybridRestartable` (nondegeneracy of
the restarted moment) to absolute summability of one-shell connected vacuum
orders. Neither smallness nor a neighbourhood of `1` is used: the scalar part is
an exponential.

* `physicalT3HybridRestartable_zero_of_summableOrders` (`k = 0`): the regular
  torus moment of an even UV polynomial with nonzero scalar part, when the
  shell-`0` native regular vacuum orders are absolutely summable.
* `physicalT3HybridRestartable_of_summablePreparedOrders` (`k ≠ 0`): torus shell
  `k` integrated from an even, scalar-free prepared input whose prepared vacuum
  orders of shell `k` are absolutely summable.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance restartableRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance restartableSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- **Restartability at `k = 0` from summable shell-`0` orders.** -/
theorem physicalT3HybridRestartable_zero_of_summableOrders {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (X : CoefficientRgFiniteSource E)
    (hEven : GrassmannEven (UV X)) (hUV : grassmannScalarPart G.modes (UV X) ≠ 0)
    (hSum : Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u (UV X) 0 r‖)) :
    PhysicalT3HybridRestartable G A u UV Pin 0 X := by
  have hM : physicalT3HybridRestartMoment G A u UV Pin 0 X =
      physicalT3RegularMoment G A u (UV X) 1 := by
    simp [physicalT3HybridRestartMoment]
  rw [PhysicalT3HybridRestartable, hM]
  refine ⟨physicalT3_regularMoment_even_of_uvEven G A u (UV X) hEven 1, ?_⟩
  exact (physicalT3_nativeRegularVacuum_of_summableOrders G A u (UV X) hEven 1
    (Complex.log (grassmannScalarPart G.modes (UV X))) (Complex.exp_log hUV).symm
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hSum) 1 le_rfl).2

/-- The scalar part of one prepared torus shell is the exponential of the summed
prepared vacuum orders of that shell. -/
theorem physicalT3PreparedStep_scalar_eq_exp_of_summable (k : ℕ) (P : Algebra G.modes)
    (hP : IsNilpotent P)
    (hSum : Summable (fun r => ‖physicalT3PreparedVacuumOrder G A u P k r‖)) :
    grassmannScalarPart G.modes (physicalT3PreparedStep G A u k P) =
      Complex.exp (∑' r, physicalT3PreparedVacuumOrder G A u P k r) := by
  let C := physicalT3HybridCovariance G A u k
  let f := gaussianCovarianceFunctional C
  have hf : f 1 = 1 := by
    change gaussianCovarianceFunctional C 1 = 1
    rw [gaussianCovarianceFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
      gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hlog := firstSourceFunctional_exp_log_of_summable f.toContinuousLinearMap hf P hSum
  change NormedSpace.exp (∑' r, physicalT3PreparedVacuumOrder G A u P k r) =
    f (NormedSpace.exp P) at hlog
  rw [physicalT3PreparedStep, physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id,
    AlgHom.id_apply, ← firstBulkNormedExp_eq_nilpotentExp P hP]
  exact ((congrFun Complex.exp_eq_exp_ℂ _).trans hlog).symm

/-- **Restartability at `k ≠ 0` from summable prepared orders** of the
prepared input `Pin k X` (even and scalar-free). -/
theorem physicalT3HybridRestartable_of_summablePreparedOrders {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (k : ℕ) (hk : k ≠ 0)
    (X : CoefficientRgFiniteSource E)
    (hEven : GrassmannEven (Pin k X)) (hScalar : grassmannScalarPart G.modes (Pin k X) = 0)
    (hSum : Summable (fun r => ‖physicalT3PreparedVacuumOrder G A u (Pin k X) k r‖)) :
    PhysicalT3HybridRestartable G A u UV Pin k X := by
  have hM : physicalT3HybridRestartMoment G A u UV Pin k X =
      physicalT3PreparedStep G A u k (Pin k X) := by
    simp [physicalT3HybridRestartMoment, hk]
  have hnil := grassmannEven_zeroScalar_isNilpotent (Pin k X) hEven hScalar
  rw [PhysicalT3HybridRestartable, hM]
  refine ⟨?_, ?_⟩
  · have hexp : GrassmannEven (IsNilpotent.exp (Pin k X)) := by
      rw [grassmannEven_iff_parityMap, IsNilpotent.map_exp hnil,
        (grassmannEven_iff_parityMap _).mp hEven]
    exact shellMoment_even _ _ _ hexp
  · rw [physicalT3PreparedStep_scalar_eq_exp_of_summable G A u k (Pin k X) hnil hSum]
    exact Complex.exp_ne_zero _

end

end TiltedIsing.Impl.RG.Packet3

