-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPlaneBudget
public import TiltedIsing.Impl.Reference.ContinuumFixedPlacementLimit
import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLineOrientation
import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import TiltedIsing.Impl.RG.ReferencePlanarResidualScale
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # Orientation of the actual restored receiving history -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary contraction in the restored C.3 word uses a negative
multiple of the native placement covariance in unscaled positions.
The minus sign accounts for the opposite order of the displacement
in the two covariance conventions (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredRestoredCovariance_eq_scaledPlacement
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) {q : ℕ} (b w : Fin q → ℤˣ × (ℝ × ℝ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    (Matrix.of (fun i k => ∑ l,
      packet7C3RetainedPositionProbe c L T a (decide ((b i).1 = 1),true) (b i).2 (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L T a (decide ((w k).1 = 1),false) (w k).2 (phiIdx l true)) :
        Matrix (Fin q) (Fin q) ℂ) =
      (-(P.sqrtDisc : ℂ) / (s : ℂ)) • nativeReceivingPlacementCovariance D g j L
        (fun i => ((b i).1, s⁻¹ • (b i).2)) (fun i => ((w i).1, s⁻¹ • (w i).2)) := by
  intro P c s T a
  have hc : 0 < c := packet7Radius_pos D
  let z := nativeStepRatio D g j
  apply Matrix.ext
  intro i k
  have h := nativeCenteredRetainedProbe_contract D g 1 hL j 0 0
    (decide ((b i).1 = 1)) (decide ((w k).1 = 1)) (b i).2 (w k).2
  simp only [zero_mul, add_zero, mul_one] at h
  change _ = (-(P.sqrtDisc : ℂ) / (s : ℂ)) *
    (nativeReceivingPlacementCovariance D g j L
      (fun i => ((b i).1, s⁻¹ • (b i).2)) (fun i => ((w i).1, s⁻¹ • (w i).2))) i k
  rw [Matrix.of_apply, h]
  have hchir : decide ((b i).1 = 1) = decide ((w k).1 = 1) ↔ (b i).1 = (w k).1 := by
    rcases Int.units_eq_one_or (b i).1 with hb | hb <;>
      rcases Int.units_eq_one_or (w k).1 with hw | hw <;> rw [hb, hw] <;> decide
  simp only [nativeReceivingPlacementCovariance, Matrix.of_apply, hchir]
  by_cases he : (b i).1 = (w k).1
  · simp only [he, ite_true]
    have hcolor : (if decide ((w k).1 = 1) then (1 : ℤˣ) else -1) = (w k).1 := by
      rcases Int.units_eq_one_or (w k).1 with h₁ | h₁ <;> simp [h₁]
    rw [hcolor, ← smul_sub]
    have hrev : s⁻¹ • ((w k).2 - (b i).2) = -(s⁻¹ • ((b i).2 - (w k).2)) := by
      rw [← neg_sub, smul_neg]
    rw [hrev, torusProbeKernel_neg_of_parity c hc hL
      (P.shellMultiplier c j z (w k).1) (-1) (fun p => by rw [P.shellMultiplier_neg, neg_one_mul])]
    rw [neg_one_mul]
    rfl
  · simp [he]

/-- Scaling the signed Wick covariance of a fixed compatible history
contributes exactly one power per contracted pair across the tree and
the residual determinant. -/
theorem nativeCenteredProjectedHistory_covariance_smul
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length) (C : Matrix (Fin q) (Fin q) ℂ) (a : ℂ) :
    referenceUV_markedDensity A id id e (a • C) u S H =
      a^q * referenceUV_markedDensity A id id e C u S H := by
  classical
  have hp : contractionCovarianceProduct (a • C) H =
      a^S.toList.length * contractionCovarianceProduct C H := by
    rw [jetKernelOneStep_history_covariance_prod, jetKernelOneStep_history_covariance_prod]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hq : a^q = a^S.toList.length * a^(q-S.toList.length) := by
    rw [← pow_add, Nat.add_sub_of_le (contractionHistory_le H)]
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul,
    hp, referencePlanar_residualIntegral_smul, hq]
  ring

/-- One actual restored receiving history has the canonical plane
limit in the same positions, including its Wick signs. The displacement
conventions differ by one minus sign per contracted pair (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem tendsto_nativeCenteredProjectedRestoredHistory
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ < 1)
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length) (b w : Fin q → ℤˣ × (ℝ × ℝ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let K (L : ℝ) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k => ∑ l,
      packet7C3RetainedPositionProbe c L (s*L) a (decide ((b i).1 = 1),true) (b i).2 (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      packet7C3RetainedPositionProbe c L (s*L) a (decide ((w k).1 = 1),false) (w k).2 (phiIdx l true)
    let C := absorbedPlanarShellCovariance nativeCenteredCanonicalParameters 2 j (nativeStepRatio D g j) b w
    Filter.Tendsto (fun L => referenceUV_markedDensity A id id e (K L) u S H) Filter.atTop
      (nhds ((-1 : ℂ)^q * referenceUV_markedDensity A id id e C u S H)) := by
  intro P c s a K C
  let b' (i : Fin q) := ((b i).1, s⁻¹ • (b i).2)
  let w' (i : Fin q) := ((w i).1, s⁻¹ • (w i).2)
  let C' := absorbedPlanarShellCovariance P c j (nativeStepRatio D g j) b' w'
  let d : ℂ := ((P.sqrtDisc / s : ℝ) : ℂ)
  have hd : -(P.sqrtDisc : ℂ) / (s : ℂ) = -d := by
    simp only [d, Complex.ofReal_div, neg_div]
  have hC : d • C' = C :=
    selectedCentered_restoredPlanarCovariance_eq D j (nativeStepRatio D g j) b w
  rw [← hC, nativeCenteredProjectedHistory_covariance_smul, ← mul_assoc, ← mul_pow, neg_one_mul]
  have h := (tendsto_nativeReceiving_markedPlacement D g j hz A e u S hS H b' w').const_mul ((-d)^q)
  apply h.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
  change (-d)^q * referenceUV_markedDensity A id id e (nativeReceivingPlacementCovariance D g j L b' w') u S H =
    referenceUV_markedDensity A id id e (K L) u S H
  have hLcov : K L = (-(P.sqrtDisc : ℂ) / (s : ℂ)) •
      nativeReceivingPlacementCovariance D g j L b' w' :=
    nativeCenteredRestoredCovariance_eq_scaledPlacement D g hL j b w
  rw [hd] at hLcov
  rw [hLcov, nativeCenteredProjectedHistory_covariance_smul]

end TiltedIsing.Impl.Reference.Packet7R1
