-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnShellBudget
public import TiltedIsing.Impl.Reference.NativeColumnPrice
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import TiltedIsing.Impl.Reference.PositionTorusRowsFinite
import TiltedIsing.Impl.Reference.PositionTorusConnectedSeries
import Mathlib.Tactic

/-! # The linear bound for the carry and Wick rows of a marked column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped BigOperators

/-- The carry, unary and rooted connected estimates combine on the
selected torus shell. The incoming marked divisor is paid using
the working degree weight `24ρ/25`. The first shell admits nonlocal
marked quadratic words from the UV seed. -/
theorem selectedPositionTorusColumn_noncontact_mass_le_of_inputs
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
    let D := packet7C3SelectedChart P i
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := packet7InitialRadius D/2*L
    ‖nativeStepRatio D g j‖ ≤ 1/201 →
    ∀ {L : ℝ}, 0 < L →
    ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)] (κ ρ : ℝ),
    0 < κ → κ ≤ κ₀ → 0 < ρ → 20 * Real.sqrt Γ ≤ ρ → 1 < R*T L →
    ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (contacts : NativePositionWordLabels C) (U : NativePositionWords labels) (a : ∀ m, C m → ℂ),
    (∀ n l k, (labels.directions n l k).length ≤ 2) →
    (j = 0 ∨ ∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → ∃ z, U 1 l = VectorMeasure.dirac 0 z) →
    (∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun k => R • y k)
      ∂(U n l).variation) < ⊤) →
    let A := (24/25 : ℝ)*ρ
    let E := nativeJetFamilyMass (labels.degree 0) (T L) κ A R R (labels.directions 0) (U 0)
    let M := nativeJetFamilyMass (labels.degree 1) (T L) κ ρ R R (labels.directions 1) (U 1)
    ENNReal.ofReal θ * E ≤ 1/2 →
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsT labels contacts D g j L U a
    let cost := nativePositionTorusTrimCost κ
    let carryRate : ℝ≥0∞ := if j = 0 then 32 * ENNReal.ofReal cost else 51/100
    let mass (l : NativePositionShellLabel labels (C := C) 1) :=
      nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
    (∑' l : {l : NativePositionShellLabel labels (C := C) 1 // ∀ d : C 1, l ≠ .contact d},
      mass l.val) ≤
      (carryRate + ENNReal.ofReal (512*Γ/A^2 * cost) +
        ENNReal.ofReal (64*cost*θ) * E) * M := by
  obtain ⟨Γu, κu, hΓu, hκu, hunary⟩ := nativePositionShellRowsT_unary_mass_le P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hconnected⟩ :=
    selectedPositionTorusConnectedSeries_mass_of_activity P
  let Γ := max Γu Γc
  let κ₀ := min κu κc
  have hΓ : 1 ≤ Γ := hΓu.trans (le_max_left ..)
  refine ⟨θ, Γ, κ₀, hθ, hΓ, lt_min hκu hκc, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ ρ hκ hκ₀ hρ hGram hRT I C labels contacts U a hdirs
    hatom hWin A E M hsmall new rows cost carryRate mass
  let d := (nativeDivisor D g j)⁻¹
  have hd : ‖d‖ ≤ 201/200 := nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨hrU, hrC, hrG⟩ := nativeColumn_workingWeight_reserves hρ.le (by linarith) hGram
  have hcarry : (∑' i : I 1, ∑' b, mass (.carry i b)) ≤ carryRate * M := by
    by_cases hj : j = 0
    · simp only [carryRate, ite_eq_left hj]
      exact nativePositionShellRowsT_carry_mass_le_of_divisorGuard labels contacts D g j L κ ρ
        U a 1 hκ hρ.le (by simpa [d] using hd.trans (by norm_num : (201 : ℝ)/200 ≤ 2)) (hWin 1)
    · simp only [carryRate, ite_eq_right hj]
      exact nativePositionShellRowsT_carry_mass_le_of_smallDisc labels contacts D g j L κ ρ
        U a 1 hκ.le hρ.le (hatom.resolve_left hj) hRT (by simpa [d] using hd)
  have hU := hunary i g j hz' hL κ hκ (hκ₀.trans (min_le_left ..)) labels contacts 1 U a ρ A
    hρ.le hA (by simpa using hrU) ((le_max_left Γu Γc).trans hrG) (hdirs 1) (hWin 1)
  have hC' : ρ * Real.sqrt (1/2) + 4*Real.sqrt Γc ≤ A := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
      (show (0 : ℝ) ≤ 4 by norm_num))).trans hrC
  have hC := hconnected i g j hz' hL κ hκ (hκ₀.trans (min_le_right ..)) labels U hdirs 1 ρ A hρ.le
    (by simpa using hC') hWin (by simpa only [E, nativeJetFamilyMass, nativeJetMass,
      ite_true, eq_self, one_pow, one_smul] using hsmall)
  let Pm := nativeJetFamilyMass (labels.degree 1) (T L) κ A R R (labels.directions 1)
    (fun l => d^(labels.degree 1 l/2) • U 1 l)
  have hPm : Pm ≤ M := by
    exact nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree 1) (labels.even 1)
      (labels.directions 1) (T L) κ R A ρ hA.le d
      (nativeColumn_workingWeight_mul_sqrt_divisor_le hρ.le hd) (U 1)
  have hu :
      (∑' p : NativePositionShellTuple I 1 0,
        ∑' l : NativePositionWickBranch labels 1 p, mass (.wick 0 p l.1.val l.1.property l.2)) ≤
      ENNReal.ofReal (512*Γ/A^2 * cost) * M := by
    refine hU.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hPm)
    have hcost : 0 ≤ cost := by dsimp [cost, nativePositionTorusTrimCost]; positivity
    gcongr
    exact le_max_left Γu Γc
  have hconn := nativePositionShellRowsT_connected_mass_le labels contacts D g j L κ ρ U a 1
  have hc :
      (∑' n : ℕ, ∑' p : NativePositionShellTuple I 1 (n+1),
        ∑' l : NativePositionWickBranch labels 1 p, mass (.wick (n+1) p l.1.val l.1.property l.2)) ≤
      (ENNReal.ofReal (64*cost*θ) * E) * M := by
    refine hconn.trans (hC.trans ?_)
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, eq_self, ite_true, one_pow, one_smul]
    change 64 * ENNReal.ofReal cost * ENNReal.ofReal θ * Pm * E ≤ _
    have hcost : 0 ≤ cost := by dsimp [cost, nativePositionTorusTrimCost]; positivity
    have h64 : (64 : ℝ≥0∞) = ENNReal.ofReal 64 := by norm_num
    rw [h64, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    calc
      _ = (ENNReal.ofReal (64 * cost * θ) * E) * Pm := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl hPm
  rw [nativePositionShellLabel_tsum_noncontact labels 1 mass, tsum_eq_zero_add' ENNReal.summable]
  calc
    _ ≤ carryRate * M + (ENNReal.ofReal (512*Γ/A^2 * cost) * M +
        (ENNReal.ofReal (64*cost*θ) * E) * M) :=
      add_le_add hcarry (add_le_add hu hc)
    _ = _ := by rw [add_mul, add_mul, add_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
