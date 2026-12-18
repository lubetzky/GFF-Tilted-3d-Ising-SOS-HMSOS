-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import TiltedIsing.Impl.RG.ReferencePlanarGMT20Momentum
import Mathlib.Tactic

/-! # Sampling plateau of the actual native receiving mask -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

private theorem packet7C3_chartInv_momentumNorm (G : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    let P := packet7C3Parameters G
    planeNorm (P.chartInv q) = momentumNorm (G.A q) / P.sqrtDisc := by
  intro P
  let D := referenceLatticeOriented G
  let A := referenceLatticeOrientedMatrix G
  have hD : momentumNorm (D.A q) = momentumNorm (G.A q) := by
    unfold D referenceLatticeOriented
    split_ifs
    · rfl
    · exact momentumNorm_referenceLatticeReflection _
  rw [referencePlanar_gmt20_chartInv_norm, ← hD, ← referenceLatticeAdaptedMatrix_apply D]
  congr 1
  change momentumNorm (-(A 1 0) * q.1 - A 1 1 * q.2, A 0 0 * q.1 + A 0 1 * q.2) =
    momentumNorm (referenceLatticeMatrixApply A q)
  simp only [momentumNorm, referenceLatticeMatrixApply]
  congr 1
  ring

/-- A mode retained by the actual native receiving mask lies in the
closed plateau at that depth. The conversion uses the oriented
velocities and the determinant factor in the initial radius. -/
theorem packet7C3NativeLowMode_mem_samplingPlateau
    (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ)
    (i : Fin (irDim (packet7InitialRadius G) L))
    (hi : i ∈ lowShellModes (packet7InitialRadius G) L j) :
    let P := packet7C3Parameters G
    let k := ((irEquiv (packet7InitialRadius G) L).symm i).1.val
    momentumNorm (P.modeMomentum L k) ≤ jetEnlargedSamplingRadius G j := by
  intro P k
  let q := P.modeMomentum L k
  have hlow : planeNorm (adaptedMode L k) ≤ packet7InitialRadius G / 2 ^ j := by
    simpa only [lowShellModes, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hRadius : (packet7InitialRadius G / 2 ^ j) * P.sqrtDisc = 2 * infraredScale G.shell j := by
    unfold packet7InitialRadius infraredScale
    rw [← packet7C3_discriminant_eq G]
    change (2 * G.shell.dStar.val / P.sqrtDisc / 2 ^ j) * P.sqrtDisc =
      2 * (G.shell.dStar.val / 2 ^ j)
    field_simp [P.sqrtDisc_pos.ne']
  have hq : momentumNorm (G.A q) ≤ 2 * infraredScale G.shell j := by
    rw [← hRadius, ← div_le_iff₀ P.sqrtDisc_pos, ← packet7C3_chartInv_momentumNorm,
      P.chartInv_modeMomentum]
    exact hlow
  let z : ℂ := ⟨q.1, q.2⟩
  have hz : z ∈ jetAdaptedLowRegion G j := hq
  have hPlateau := jetAdaptedLowRegion_subset_enlargedBall G j hz
  rw [Metric.mem_closedBall, dist_zero_right, jetComplexCoordinates_norm] at hPlateau
  exact hPlateau

/-- The signed physical momentum of a receiving occurrence satisfies
the product-norm radius in the native coefficient readout. -/
theorem packet7C3NativeLowMode_signed_mem_samplingPlateau
    (G : AdaptedInfraredCutoffData) (j : ℕ) (L : ℝ) (α : Fin 4)
    (i : Fin (irDim (packet7InitialRadius G) L))
    (hi : i ∈ lowShellModes (packet7InitialRadius G) L j) :
    let P := packet7C3Parameters G
    let k := ((irEquiv (packet7InitialRadius G) L).symm i).1.val
    ‖jetLabelSign α • P.modeMomentum L k‖ ≤ jetEnlargedSamplingRadius G j := by
  intro P k
  let q := P.modeMomentum L k
  have hs : ‖jetLabelSign α‖ = 1 := by
    unfold jetLabelSign
    split_ifs <;> simp
  rw [norm_smul, hs, one_mul]
  have hq : ‖q‖ ≤ momentumNorm q := by
    change max ‖q.1‖ ‖q.2‖ ≤ Real.sqrt (q.1^2 + q.2^2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs q.1, ← Real.sqrt_sq_eq_abs q.2]
    exact max_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg q.2)))
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg q.1)))
  exact hq.trans (packet7C3NativeLowMode_mem_samplingPlateau G j L i hi)

end TiltedIsing.Impl.Reference
