-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog
import Mathlib.Tactic

/-! # Receiving readouts of recursive shell representatives -/

public section

open PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers

/-- The outgoing receiving projection absorbs the incoming projection. -/
theorem nativeReceivingLowModeProjection_succ_apply
    (c L : ℝ) (hc : 0 < c) (j : ℕ) (X : Alg (irDim c L)) :
    nativeReceivingLowModeProjection c L (j+1) (nativeReceivingLowModeProjection c L j X) =
      nativeReceivingLowModeProjection c L (j+1) X := by
  classical
  simp only [nativeReceivingLowModeProjection_eq]
  apply (basis _).ext_elem_iff.mpr
  intro u
  simp only [repr_torus]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * (basis _).coord u X) (Finset.prod_congr rfl fun i _ => ?_)
  by_cases hi : blockMode i ∈ lowShellModes c L (j+1)
  · simp [hi, lowShellModes_succ_subset c hc L j hi]
  · simp [hi]

/-- Field-divided carry on the outgoing mask can be read directly from
the incoming signed sum. The summands keep their incoming addresses. -/
theorem hasSum_nativeRecursiveCarry_of_receivingRows
    {I : Type*} (c L : ℝ) (hc : 0 < c) (j : ℕ) (ζ : ℂ)
    (row : I → Alg (irDim c L)) (X : Alg (irDim c L))
    (hRows : ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ Y, read (nativeReceivingLowModeProjection c L j Y) = read Y) →
        HasSum (fun i => read (row i)) (read (nativeReceivingLowModeProjection c L j X)))
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (hRead : ∀ Y, read (nativeReceivingLowModeProjection c L (j+1) Y) = read Y) :
    HasSum (fun i => read (rescaleEven ζ (row i))) (read (rescaleEven ζ X)) := by
  let Q := nativeReceivingLowModeProjection c L j
  let R := nativeReceivingLowModeProjection c L (j+1)
  let test := read.comp (rescaleEven ζ)
  have hQR (Y : Alg (irDim c L)) : test (Q Y) = test Y := by
    change read (rescaleEven ζ (Q Y)) = read (rescaleEven ζ Y)
    calc
      _ = read (R (rescaleEven ζ (Q Y))) := (hRead _).symm
      _ = read (R (rescaleEven ζ Y)) := by
        have hComm (Z : Alg (irDim c L)) : R (rescaleEven ζ Z) = rescaleEven ζ (R Z) := by
          simp only [R, nativeReceivingLowModeProjection_eq]
          exact torus_rescale _ _ _
        rw [hComm, hComm, nativeReceivingLowModeProjection_succ_apply c L hc j]
      _ = _ := hRead _
  simpa only [test, LinearMap.comp_apply] using (hQR X ▸ hRows test hQR)

/-- Ordinary Wick order one and every higher connected order descend
to the incoming receiving readout, including after the outgoing field
division and subtraction of a common local counterterm. -/
theorem nativeRecursiveOrdinaryOrder_eq_of_receivingReadout
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j n : ℕ) (ζ : ℂ)
    (X Y K : Alg (irDim (packet7InitialRadius G) L)) :
    let c := packet7InitialRadius G
    let Q := nativeReceivingLowModeProjection c L j
    let R := nativeReceivingLowModeProjection c L (j+1)
    let C := nativeReceivingCovariance G g L j
    Q X = Q Y →
      R (rescaleEven ζ (stepLogCoefficient C (substitute X) n - K)) =
        R (rescaleEven ζ (stepLogCoefficient C (substitute Y) n - K)) := by
  intro c Q R C hXY
  have hSub (Z : Alg (irDim c L)) : Q (substitute Z) = substitute (Q Z) :=
    torus_substitute_of_mode (fun a => if a ∈ lowShellModes c L j then 1 else 0) Z
  have hOrder : Q (stepLogCoefficient C (substitute X) n) =
      Q (stepLogCoefficient C (substitute Y) n) := by
    simp only [stepLogCoefficient_eq_cumulant, map_smul]
    exact congrArg ((n.factorial : ℂ)⁻¹ • ·)
      (nativeReceivingCumulant_projected_eq_of_mask (V := Fin n) G g L j
        (fun _ => substitute X) (fun _ => substitute Y) (fun _ => by rw [hSub, hSub, hXY]))
  have hQRescale (Z : Alg (irDim c L)) : Q (rescaleEven ζ Z) = rescaleEven ζ (Q Z) := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    exact torus_rescale _ _ _
  have hPrepared :
      Q (rescaleEven ζ (stepLogCoefficient C (substitute X) n - K)) =
        Q (rescaleEven ζ (stepLogCoefficient C (substitute Y) n - K)) := by
    simp only [hQRescale, map_sub, hOrder]
  have hc : 0 < c := packet7Radius_pos G
  simpa only [R, Q, nativeReceivingLowModeProjection_succ_apply c L hc j] using
    congrArg R hPrepared

/-- The source-root order zero and all mixed connected orders descend to
the two receiving readouts. The source receives its incoming field
division before applying the marked shell series. -/
theorem nativeRecursiveMarkedOrder_eq_of_receivingReadout
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j n : ℕ) (ζ : ℂ)
    (X Y J K : Alg (irDim (packet7InitialRadius G) L)) :
    let c := packet7InitialRadius G
    let Q := nativeReceivingLowModeProjection c L j
    let R := nativeReceivingLowModeProjection c L (j+1)
    let F := partialWick (nativeReceivingCovariance G g L j)
    Q X = Q Y → Q J = Q K →
      R (coeff n (markedStepLogSeries F (substitute X) (substitute (rescaleEven ζ J)))) =
        R (coeff n (markedStepLogSeries F (substitute Y) (substitute (rescaleEven ζ K)))) := by
  intro c Q R F hXY hJK
  have hQRescale (Z : Alg (irDim c L)) : Q (rescaleEven ζ Z) = rescaleEven ζ (Q Z) := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    exact torus_rescale _ _ _
  have hOrder := nativeMarkedStepLog_coeff_projected_eq_of_mask G g L j X Y
    (rescaleEven ζ J) (rescaleEven ζ K) hXY (by rw [hQRescale, hQRescale, hJK]) n
  change Q (coeff n (markedStepLogSeries F (substitute X) (substitute (rescaleEven ζ J)))) =
    Q (coeff n (markedStepLogSeries F (substitute Y) (substitute (rescaleEven ζ K)))) at hOrder
  have hc : 0 < c := packet7Radius_pos G
  simpa only [R, Q, nativeReceivingLowModeProjection_succ_apply c L hc j] using
    congrArg R hOrder

/-- A single signed row series on the receiving mask has a unique masked
target. This is the equality needed to apply the shell order congruences
when changing representatives. -/
theorem nativeReceivingTarget_eq_of_sameRows
    {I : Type*} (c L : ℝ) (j : ℕ) (rows : I → Alg (irDim c L)) (X Y : Alg (irDim c L)) :
    let Q := nativeReceivingLowModeProjection c L j
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun i => read (rows i)) (read (Q X))) →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun i => read (rows i)) (read (Q Y))) →
    Q X = Q Y := by
  intro Q hX hY
  have hId (Z : Alg (irDim c L)) : Q (Q Z) = Q Z := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro i
    split_ifs <;> norm_num
  apply (basis _).ext_elem_iff.mpr
  intro u
  let read := ((basis (irDim c L)).coord u).comp Q.toLinearMap
  have hRead (Z : Alg (irDim c L)) : read (Q Z) = read Z :=
    congrArg ((basis _).coord u) (hId Z)
  simpa only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hId, Module.Basis.coord_apply] using
    (hX read hRead).unique (hY read hRead)

end TiltedIsing.Impl.Reference.Packet7R1
