-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.C3QuarticLimit
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceTerminalMarks
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # Uniform terminal scalar and quartic bounds on the selected prefix -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The prescribed outgoing scalar is small and the pure quartic at the
actual outgoing divisor has bounded size on every guarded prefix. The
scale cap, activity ceiling, and normalized quartic bound precede the
member and chart. -/
theorem selectedNativePrescribedReadouts_le_of_prefixGuards
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r M : ℝ, 0 < S ∧ 0 < r ∧ 0 < M ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
          let D := packet7C3SelectedChart P i
          let l (k : Fin (j+1)) := packet7C3ComplexQuartic D k.val g
          let z (k : Fin (j+1)) := nativeStepRatio D g k.val
          (∀ k ≤ j, ‖packet7C3ComplexQuartic D k g‖ ≤ r) →
          (∀ k ≤ j+1, ‖nativeStepRatio D g k‖ ≤ 1/201) →
          ‖criticalComplexPrefixScalar D j (l, z)‖ ≤ 1/2 ∧
          ‖criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix l)
            (criticalExtendComplexPrefix z) j / (nativeDivisor D g (j+1))^2‖ ≤ M := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨r₀, B, hr₀, hB, hTerminal⟩ :=
    coefficientRgPrescribedReferenceBeta_le_of_shellControl C hCalc hm
  obtain ⟨K, hK, hReadout⟩ :=
    coefficientRgPrescribedReferenceReadouts_le_of_shellControl C hCalc
  let r := min r₀ C.ε₀
  have hr : 0 < r := lt_min hr₀ C.epsilon_pos
  refine ⟨S, r, (r + K*r^2)*(201/200)^2, hS, hr, by positivity, ?_⟩
  intro W b s P hs i g j D l z hl hz
  let q := criticalExtendComplexPrefix l
  let u := criticalExtendComplexPrefix z
  have hq k (hk : k ≤ j) : ‖q k‖ ≤ r := by
    simpa only [q, l, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)] using hl k hk
  have hu k (hk : k ≤ j) : ‖u k‖ ≤ 1/96 := by
    simpa only [u, z, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)] using
      (hz k (hk.trans (Nat.le_succ _))).trans (by norm_num : (1 : ℝ)/201 ≤ 1/96)
  obtain ⟨hlin, hShell⟩ := hShell W s b P hs i.1 i.2
  have hControls k (hk : k ≤ j) := (hShell u k (hu k hk)).1.2
  have hS' := (hTerminal D q u j r hr.le (min_le_left ..) hlin hq hu hControls).1.2
  have hQ := (hReadout D q u j r hr.le (min_le_right ..) hq hu hControls).2
  refine ⟨hS', ?_⟩
  have hQuartic : ‖criticalComplexPrescribedQuartic D q u j‖ ≤ r + K*r^2 := by
    calc
      _ = ‖q j + (criticalComplexPrescribedQuartic D q u j - q j)‖ := by
        rw [add_sub_cancel]
      _ ≤ ‖q j‖ + ‖criticalComplexPrescribedQuartic D q u j - q j‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hq j le_rfl) hQ
  rw [div_eq_mul_inv, norm_mul, ← inv_pow, norm_pow]
  have hInv := nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) (hz (j+1) le_rfl)
  gcongr

end TiltedIsing.Impl.Reference.Packet7R1
