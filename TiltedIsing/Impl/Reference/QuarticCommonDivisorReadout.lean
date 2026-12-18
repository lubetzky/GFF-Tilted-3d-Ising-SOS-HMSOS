-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellWithContacts
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import Mathlib.Tactic

/-! # The signed quartic difference in the actual receiving units -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary matched contact and the unrescaled pure coefficient give
the common-divisor endpoint difference after one outgoing field division.
The kinetic contact vanishes on the quartic colour word. -/
theorem nativePositionQuartic_commonDivisorDifference_eq_of_signedContacts
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U V : NativePositionWords labels) :
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    let ζ := nativeDivisor D g (j+1)
    let Δ : ℂ := (packet7C3Parameters D).sqrtDisc
    let contact (d : ℂ) (Y : NativePositionWords labels) :=
      nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) d Y 0 lab
    let Q := criticalComplexPrescribedQuartic D
      (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => packet7C3ComplexQuartic D k.val g))
      (criticalExtendComplexPrefix (fun (k : Fin (j+1)) => nativeStepRatio D g k.val)) j
    contact ζ U - nativePositionKineticContacts D g (j+1) 0 lab =
      nativePositionPrescribedContacts D g 1 (j+1) 0 lab →
    Δ^2 * contact 1 V = Q →
    packet7C3ComplexQuartic D (j+1) g - Q / ζ^2 =
      (Δ^2 * ζ⁻¹ ^ 2) * (contact 1 U - contact 1 V) := by
  intro lab ζ Δ contact Q hActual hPure
  have hΔ : Δ^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (packet7C3Parameters D).sqrtDisc_pos.ne')
  have hPrescribed : nativePositionPrescribedContacts D g 1 (j+1) 0 lab =
      packet7C3ComplexQuartic D (j+1) g / Δ^2 := by
    change nativePositionPrescribedOrdinaryContacts D g (j+1) lab = _
    simp only [lab, nativePositionPrescribedOrdinaryContacts, ite_true, packet7C3NativeOrdinaryHistory, Δ]
  have hRescale : contact ζ U = ζ⁻¹ ^ 2 * contact 1 U := by
    have hDegree : nativePositionLocalWordLabels.degree 0 lab = 4 := rfl
    simpa only [contact, ite_true, hDegree, show (4 : ℕ) / 2 = 2 from rfl] using
      nativePositionShellTaylorContacts_eq_rescale labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) ζ U 0 lab
  change contact ζ U - 0 = _ at hActual
  rw [sub_zero, hPrescribed, hRescale] at hActual
  have hNative : packet7C3ComplexQuartic D (j+1) g = Δ^2 * (ζ⁻¹ ^ 2 * contact 1 U) :=
    by simpa only [mul_comm (Δ^2)] using ((eq_div_iff hΔ).mp hActual).symm
  rw [hNative, ← hPure, div_eq_mul_inv, ← inv_pow]
  ring

/-- The chart factor that converts quartic contacts to native units has
a uniform upper bound over the selected weights and parameters. -/
theorem packet7C3SelectedChart_sqrtDisc_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc ≤ 2 * (1 + b * s.val) := by
  let D := packet7C3SelectedChart P i
  let Δ := (packet7C3Parameters D).sqrtDisc
  have hΔ : 0 < Δ := (packet7C3Parameters D).sqrtDisc_pos
  have hM : 0 < 1 + b * s.val :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)
  have hc : packet7InitialRadius D / 2 = s.val / (2 * Δ) := by
    have hO : (P.O i.1 i.2).shell.dStar = s := (P.chart i.1 i.2).1
    have hD : D.shell.dStar.val = s.val / 2 := congrArg (fun x => x.val / 2) hO
    unfold packet7InitialRadius
    rw [hD, ← packet7C3_discriminant_eq]
    change 2 * (s.val / 2) / Δ / 2 = _
    ring
  have hWidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  change s.val / (4 * (1 + b * s.val)) ≤ packet7InitialRadius D / 2 at hWidth
  rw [hc] at hWidth
  have h := (div_le_div_iff₀ (by positivity) (by positivity)).mp hWidth
  have h' := le_of_mul_le_mul_left (show s.val * (2 * Δ) ≤
      s.val * (4 * (1 + b * s.val)) from h) s.property
  change Δ ≤ 2 * (1 + b * s.val)
  linarith

end TiltedIsing.Impl.Reference.Packet7R1
