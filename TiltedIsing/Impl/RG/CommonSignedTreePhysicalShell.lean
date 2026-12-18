-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStepObserved
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Field units of the physical observed shell

§5.4.2 [`sec:critical-flow`]. The native chart uses the (C.3) inner profile and
retains the full curvature divided by the cumulative normalization
of the prior shells.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open TiltedIsing.Impl.Reference.GMT17NativeShell

private theorem physicalUnitProfile_radial {q r : ℝ × ℝ} (h : momentumNorm q = momentumNorm r) :
    unitProfile q = unitProfile r := by
  simp only [unitProfile, h]

private theorem physicalUnitProfile_antitone {q r : ℝ × ℝ}
    (h : momentumNorm q ≤ momentumNorm r) :
    unitProfile r ≤ unitProfile q := by
  have hπ : 0 < Real.pi / 3 := by positivity
  unfold unitProfile
  rw [theta_of_nonneg width_pos width_le_half_pi (mul_nonneg hπ.le (momentumNorm_nonneg r)),
    theta_of_nonneg width_pos width_le_half_pi (mul_nonneg hπ.le (momentumNorm_nonneg q))]
  apply cdf_mono
  apply div_le_div_of_nonneg_right _ width_pos.le
  linarith [mul_le_mul_of_nonneg_left h hπ.le]

/-- Install the native profile in the shell API at the same
scale and dressed dispersion. -/
@[expose] noncomputable def physicalNativeShellChart (A : AdaptedInfraredCutoffData) :
    AdaptedInfraredCutoffData :=
  { A with shell := { A.shell with
    chi := unitProfile
    chi_gevreyTwo := by exact TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey
    chi_even := by intro q; exact physicalUnitProfile_radial (by simp [momentumNorm])
    chi_radial := by intro q r h; exact physicalUnitProfile_radial h
    chi_antitone := by intro q r h; exact physicalUnitProfile_antitone h
    chi_one := fun q hq => by
      have hπ : 0 < Real.pi / 3 := by positivity
      unfold unitProfile
      apply (theta_one_iff width_pos width_le_half_pi (mul_nonneg hπ.le (momentumNorm_nonneg q))).mpr
      unfold width
      nlinarith [mul_le_mul_of_nonneg_left hq hπ.le]
    chi_zero := fun q hq => by
      have hπ : 0 < Real.pi / 3 := by positivity
      unfold unitProfile
      apply theta_zero width_pos width_le_half_pi
      unfold width
      nlinarith [mul_le_mul_of_nonneg_left hq hπ.le] } }

/-- The physical scalar prefix supplies the ratios through shell j. -/
@[expose] def physicalShellRatio {j : ℕ}
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (k : ℕ) : ℂ :=
  if hk : k ≤ j then (h ⟨k, Nat.lt_succ_of_le hk⟩).2 else 0

/-- The last ratio supplies the incoming field conversion. -/
theorem physicalShellRatio_at_last {j : ℕ} (h : ConditionalRenormalizedTreesHistoryCoordinates j) :
    physicalShellRatio h j = (h (Fin.last j)).2 := by
  simp only [physicalShellRatio, dite_eq_left le_rfl]
  rfl

/-- The signed unit slope is read in the ordered plus-flavor channel
in the first quasi-momentum direction, in the convention +z L. -/
@[expose] noncomputable def physicalSlopeUnit (A : AdaptedInfraredCutoffData) : ℂˣ :=
  Units.mk0 (linearDispersion A.shell 0 (jetMomentumBasis 0)) (by
    intro h
    change A.shell.differential 0 (jetMomentumBasis 0) = 0 at h
    have he := (A.shell.differential_bijective 0).injective
      (show A.shell.differential 0 (jetMomentumBasis 0) = A.shell.differential 0 0 by
        simpa only [map_zero] using h)
    simp [jetMomentumBasis] at he)

/-- The scalar kinetic jet removed from the old interaction is the
on-site kernel with slope z L and zero constant and quartic. -/
@[expose] noncomputable def physicalKineticKernel (A : AdaptedInfraredCutoffData)
    (z : ℂ) : JetKernel A.shell.p :=
  JetKernel.localize A.shell.p A.shell.dStar.val
    ⟨fun _ => 0, fun ν a => z * linearDispersion A.shell ν (jetMomentumBasis a), 0⟩

/-- The finite signed interface uses Taylor localization and the physical
native covariance. The input family supplies the physical interaction. -/
@[expose] noncomputable def physicalTreeData {E : Type} (A : AdaptedInfraredCutoffData)
    (initial : E → SourceRGRawKernel) : Data E where
  p := A.shell.p
  s₀ := A.shell.dStar.val
  loc := Loc.taylor
  mult := fun j h => criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false j
  initial := initial

/-- The curvature divided by the prior normalization survives in the
multiplier after the field conversion. -/
theorem physicalTreeData_multiplier {E : Type} (A : AdaptedInfraredCutoffData)
    (initial : E → SourceRGRawKernel) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) (ν : Fin 2) (q : ℝ × ℝ) :
    let z := (h (Fin.last j)).2
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio h) (j-1)
    let L := linearDispersion A.shell ν q
    let Ecurv := localDispersion A.shell ν q - L
    (physicalTreeData A initial).mult j h ν q =
      (1+z) * ((nativeAdaptedInfraredShell A j q : ℂ) /
        ((1+z*(nativeAdaptedInfraredCutoff A j q : ℂ))*L + Ecurv/Z)) := by
  simp only [physicalTreeData, criticalComplexShells, jetWickAdaptedRunningMultiplier,
    Bool.false_eq_true, ite_false, physicalShellRatio_at_last]
  rfl

/-- The same multiplier generates each differentiated physical contraction. -/
theorem physicalTreeData_pairing {E : Type} (A : AdaptedInfraredCutoffData)
    (initial : E → SourceRGRawKernel) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) :
    (physicalTreeData A initial).pairing j h =
      sourceRGPairing (physicalNativeShellChart A)
        (criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio h) false) j := rfl

end TiltedIsing.Impl.RG.Packet3

