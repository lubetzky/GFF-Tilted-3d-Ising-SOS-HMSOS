-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMarkedScalarReadout

import all TiltedIsing.Impl.RG.DiracParityFullQuartic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The connected vacuum value of the actual regular moment is read on
the same prepared input as the stopped chart, including at shell zero. -/
theorem physicalT3_nativeRegularVacuumOrder_eq_sampledLogScalar
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (j r : ℕ) :
    physicalT3NativeRegularVacuumOrder G A u UV j r =
      grassmannScalarPart G.modes ((physicalT3HybridSampledShells G A u).logOrder j
        (physicalT3NativeRegularPrepared G A u UV j) r) := by
  rw [physicalT3NativeRegularVacuumOrder_eq_hybrid, physicalT3HybridVacuumOrder_eq_prepared,
    physicalT3PreparedVacuumOrder_eq_sampledLogScalar]
  cases j with
  | succ j => rw [physicalT3HybridPreparedOf_succ_eq_nativePrepared]
  | zero =>
    congr 2
    simp only [physicalT3HybridPreparedOf, physicalT3NativeRegularPrepared,
      physicalT3HybridFieldScale, physicalT3HybridKinetic]
    have hMap : diracScalarGeneratorMap (n := G.modes) 1 id id = LinearMap.id := by
      rw [diracScalarGeneratorMap, one_smul, gaussianGeneratorMap_id]
    rw [hMap, ExteriorAlgebra.map_id, AlgHom.id_apply]
    simp [bilinearForm]

/-- The order-area estimate on the prepared chart supplies the principal-log
guard for the actual sourced regular increment. -/
theorem physicalT3_nativeRegularSourceScalar_of_orderArea
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Bool → Algebra G.modes) (j : ℕ) {mass : ℝ}
    (hsmall : 2 * mass < Real.pi)
    (hEven : ∀ b, GrassmannEven (UV b))
    (hUV : ∀ b, grassmannScalarPart G.modes (UV b) ≠ 0)
    (hSum : ∀ b k, k ≤ j → Summable (fun r =>
      ‖physicalT3NativeRegularVacuumOrder G A u (UV b) k r‖)) :
    let a b k := grassmannScalarPart G.modes (physicalT3RegularMoment G A u (UV b) k)
    let P b := physicalT3NativeRegularPrepared G A u (UV b) j
    let H := physicalT3HybridSampledShells G A u
    let δ r := grassmannScalarPart G.modes (H.logOrder j (P true) r - H.logOrder j (P false) r)
    (∀ r : ℕ, ‖δ (r+1)‖ ≤ mass * (1 / 2 : ℝ) ^ r) →
    physicalT3NativeSourceScalarIncrement (a false j) (a true j)
      (a false (j+1)) (a true (j+1)) = ∑' r, δ (r+1) ∧
    ‖physicalT3NativeSourceScalarIncrement (a false j) (a true j)
      (a false (j+1)) (a true (j+1))‖ ≤ 2 * mass := by
  intro a P H δ hArea
  have hRow (r : ℕ) : δ r = physicalT3NativeRegularVacuumOrder G A u (UV true) j r -
      physicalT3NativeRegularVacuumOrder G A u (UV false) j r := by
    rw [physicalT3_nativeRegularVacuumOrder_eq_sampledLogScalar,
      physicalT3_nativeRegularVacuumOrder_eq_sampledLogScalar]
    exact map_sub (grassmannScalarPart G.modes) _ _
  have hZero (b : Bool) : physicalT3NativeRegularVacuumOrder G A u (UV b) j 0 = 0 := by
    rw [physicalT3NativeRegularVacuumOrder_eq_hybrid, physicalT3HybridVacuumOrder_eq_prepared]
    simp [physicalT3PreparedVacuumOrder, firstSourceOrdinaryLogCoefficient]
  have hδ₀ : δ 0 = 0 := by rw [hRow, hZero, hZero, sub_zero]
  have hGeometric := summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hMajor : Summable (fun r : ℕ => mass * (1 / 2 : ℝ) ^ r) := hGeometric.mul_left mass
  have hAbs : Summable (fun r : ℕ => ‖δ (r + 1)‖) :=
    hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) hArea
  have hNorm : ‖∑' r : ℕ, δ (r + 1)‖ ≤ 2 * mass := by
    refine (norm_tsum_le_tsum_norm hAbs).trans ((hAbs.tsum_le_tsum hArea hMajor).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hSumEq : (∑' r, (physicalT3NativeRegularVacuumOrder G A u (UV true) j r -
      physicalT3NativeRegularVacuumOrder G A u (UV false) j r)) = ∑' r, δ (r+1) := by
    have hf : (fun r => physicalT3NativeRegularVacuumOrder G A u (UV true) j r -
        physicalT3NativeRegularVacuumOrder G A u (UV false) j r) = δ :=
      funext fun r => (hRow r).symm
    have hTail : Summable (fun r : ℕ => δ (r + 1)) := hAbs.of_norm
    have hAll : Summable δ := (summable_nat_add_iff (f := δ) 1).1 hTail
    rw [hf, hAll.tsum_eq_zero_add, hδ₀, zero_add]
  have hBranch : ‖∑' r, (physicalT3NativeRegularVacuumOrder G A u (UV true) j r -
      physicalT3NativeRegularVacuumOrder G A u (UV false) j r)‖ < Real.pi := by
    rw [hSumEq]
    exact hNorm.trans_lt hsmall
  have hEq := (physicalT3_nativeRegularSourceScalar_eq_orderDifference_of_summable
    G A u UV j hEven hUV hSum hBranch).trans hSumEq
  exact ⟨hEq, (congrArg norm hEq).trans_le hNorm⟩

end TiltedIsing.Impl.RG.Packet3

end
