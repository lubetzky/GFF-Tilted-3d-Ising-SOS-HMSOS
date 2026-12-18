-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusCarrySplit
public import TiltedIsing.Impl.Reference.PositionShellDifferenceBudget
public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.Reference.PositionShellUnaryDifference
import TiltedIsing.Impl.Reference.PositionTorusConnectedDifference
import Mathlib.Tactic

/-! # Ordinary torus contraction with the signed contacts retained -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary torus shell has the three-quarter contraction budget
when the unary and connected prices fit the two reserves. The relevant
input discrepancy and the outgoing contact discrepancy have separate costs. -/
theorem selectedPositionTorusOrdinaryShell_difference_le_of_smallDisc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      let ζ := nativeDivisor D g (j+1)
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 201/200 →
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionTorusTrimCost κ) ≤ 1/25 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        {I C : Fin 2 → Type} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
        (U V : NativePositionWords labels) (a b : ∀ m, C m → ℂ),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂(U m l).variation) < ⊤) →
      (∀ m l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂(V m l).variation) < ⊤) →
      let price (l : I 0) := nativeJetMass (m := 0) (T L) κ ρ R R (labels.directions 0 l)
      let E := ∑' l, max (price l (U 0 l)) (price l (V 0 l))
      let Δ := nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R (labels.directions 0) (U 0 - V 0)
      let Δlocal := ∑' l, if NativePositionIrrelevantLabel labels 0 l then 0 else
        price l (U 0 l - V 0 l)
      ENNReal.ofReal θ * E ≤ 1/2 →
      320 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ * E ≤ 1/25 →
      let new := nativePositionShellWordLabels labels contacts
      let rowsU := nativePositionShellRowsT labels contacts D g j L U a
      let rowsV := nativePositionShellRowsT labels contacts D g j L V b
      let mass (l : NativePositionShellLabel labels (C := C) 0) :=
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 0 l) (rowsU 0 l - rowsV 0 l)
      nativeJetFamilyMass (new.degree 0) (T L) κ ρ (R/2) (R/2) (new.directions 0)
        (rowsU 0 - rowsV 0) ≤
      ENNReal.ofReal (decay (3/4)) * Δ +
        32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * Δlocal + ∑' l : C 0, mass (.contact l) := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := nativePositionShellRowsT_unary_differenceMass_le P
  obtain ⟨θ, Γc, κc, hθ, hΓc, hκc, hConnected⟩ :=
    selectedPositionTorusConnectedSeries_differenceMass_of_activity P
  let Γ := max Γu Γc
  refine ⟨θ, Γ, min κu κc, hθ, hΓu.trans (le_max_left ..), lt_min hκu hκc, ?_⟩
  intro i g j D R T ζ hz hζ hDiv κ hκ hκcap ρ hρ hρΓ hUnaryCap L hL _ _ _
    I C labels contacts U V a b hDirs hU hV price E Δ Δlocal hE hConnCap new rowsU rowsV mass
  let cT := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  have hcT : 0 ≤ nativePositionTorusTrimCost κ := by unfold nativePositionTorusTrimCost; positivity
  have hRoot : Real.sqrt (‖ζ⁻¹‖/2) ≤ 3/4 :=
    (Real.sqrt_le_left (by norm_num)).2 (by linarith)
  have hρRoot := mul_le_mul_of_nonneg_left hRoot hρ.le
  have hUnaryReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + ρ/4 ≤ ρ := by linarith
  have hΓρ : Γu ≤ (ρ/4)^2 := by
    have hS : Real.sqrt Γu ≤ ρ/4 := by
      linarith [Real.sqrt_le_sqrt (le_max_left Γu Γc), Real.sqrt_nonneg Γu]
    rw [← Real.sq_sqrt (zero_le_one.trans hΓu)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hS 2
  have hConnReserve : ρ * Real.sqrt (‖ζ⁻¹‖/2) + 4 * Real.sqrt Γc ≤ ρ := by
    linarith [Real.sqrt_le_sqrt (le_max_right Γu Γc)]
  have hR : 0 < R := by dsimp [R]; positivity
  have hCarry := nativePositionTorusCarry_trimmedDifferenceMass_le_of_smallDisc
    (fun l => nativePositionCarryTrim labels l) (labels.positive 0) (labels.even 0)
    (T L) κ ρ R hκ hρ.le hR 1 ζ (by simpa using hDiv) (U 0) (V 0) (hU 0) (hV 0)
  dsimp only at hCarry
  unfold nativeJetFamilyMass at hCarry
  rw [ENNReal.tsum_sigma'] at hCarry
  have hCarry' : (∑' l : I 0, ∑' k, mass (.carry l k)) ≤ (51/100 : ℝ≥0∞) * Δ + 32 * cT * Δlocal := by
    refine hCarry.trans ?_
    unfold Δ Δlocal nativeJetFamilyMass
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro l
    by_cases h : NativePositionIrrelevantLabel labels 0 l
    · have h' : 3 ≤ labels.degree 0 l / 2 + (ordinaryJetOrder (labels.directions 0 l) + (0 : Fin 2).val) := h
      simp only [ite_eq_left h', ite_eq_left h, mul_zero, add_zero, Pi.sub_apply, le_refl]
    · have h' : ¬ 3 ≤ labels.degree 0 l / 2 + (ordinaryJetOrder (labels.directions 0 l) + (0 : Fin 2).val) := h
      simp only [ite_eq_right h', ite_eq_right h, Pi.sub_apply, price]
      exact le_add_of_nonneg_left bot_le
  let wick (n : ℕ) := ∑' p : NativePositionShellTuple I 0 n,
    ∑' k : NativePositionWickBranch labels 0 p, mass (.wick n p k.1.val k.1.property k.2)
  have hu := hUnary i g j hz hL κ hκ (hκcap.trans (min_le_left ..)) labels contacts 0 U V a b ρ ρ
    hρ.le hρ (by simpa using hUnaryReserve) hΓρ (hDirs 0) (hU 0) (hV 0)
  have hu' : wick 0 ≤ (1/25 : ℝ≥0∞) * Δ := by
    refine (show wick 0 ≤ ENNReal.ofReal (512 * Γu / ρ^2 * nativePositionTorusTrimCost κ) * Δ by
      simpa only [wick, mass, rowsU, rowsV, new, D, R, T, Δ, ite_eq_left rfl, ite_true, one_pow, one_smul,
        nativeJetFamilyMass, Pi.sub_apply] using hu).trans (mul_le_mul' ?_ le_rfl)
    refine (ENNReal.ofReal_le_ofReal ?_).trans hUnaryCap
    gcongr
    exact le_max_left Γu Γc
  have hc := hConnected i g j hz hL κ hκ (hκcap.trans (min_le_right ..)) labels U V hDirs 0 ρ ρ
    hρ (by simpa using hζ) (by simpa using hConnReserve) hU hV (by
      simpa only [E, price, nativeJetMass, Fin.val_zero, Nat.add_zero, ite_eq_left rfl, ite_true,
        one_pow, one_smul] using hE)
  have hc' : (∑' n, wick (n+1)) ≤ (1/25 : ℝ≥0∞) * Δ := by
    refine (nativePositionShellRowsT_connected_differenceMass_le labels contacts D g j L κ ρ U V a b 0).trans ?_
    have hc'' : (∑' n : ℕ, ∑' h : I 0, ∑' p : Fin (n+1) → I 0,
        nativePositionTorusConnectedTupleDifferenceMass labels D g j L κ ρ U V
          (nativePositionRootedTuple h p)) ≤
        8 * cT * (32 * ENNReal.ofReal θ * E * Δ + 8 * ENNReal.ofReal θ * E * Δ) := by
      simpa only [cT, E, Δ, price, D, T, R, nativeJetMass, nativeJetFamilyMass, Pi.sub_apply,
        Fin.val_zero, Nat.add_zero, ite_eq_left rfl, ite_true, one_pow, one_smul] using hc
    refine hc''.trans ?_
    rw [← add_mul, ← mul_assoc, show 8 * cT * (32 * ENNReal.ofReal θ * E + 8 * ENNReal.ofReal θ * E) =
      320 * cT * ENNReal.ofReal θ * E by ring]
    exact mul_le_mul' hConnCap le_rfl
  have hMargin : (51/100 : ℝ≥0∞) + 1/25 + 1/25 ≤ ENNReal.ofReal (decay (3/4)) := by
    calc
      _ = 51/100 + 2/25 := by rw [add_assoc, ← two_mul]; simp [div_eq_mul_inv]
      _ = ENNReal.ofReal ((51/100 : ℝ) + 2/25) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 25)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal smallDisc_carry_add_margin_le_decay
  change (∑' l, mass l) ≤ _
  rw [nativePositionShellLabel_tsum]
  change (∑' l : I 0, ∑' k, mass (.carry l k)) +
    ((∑' n, wick n) + ∑' l : C 0, mass (.contact l)) ≤ _
  rw [tsum_eq_zero_add' (f := wick) ENNReal.summable]
  calc
    _ ≤ ((51/100 : ℝ≥0∞) * Δ + 32 * cT * Δlocal) +
        ((1/25 * Δ + 1/25 * Δ) + ∑' l : C 0, mass (.contact l)) :=
      add_le_add hCarry' (add_le_add (add_le_add hu' hc') le_rfl)
    _ = ((51/100 + 1/25 + 1/25 : ℝ≥0∞) * Δ +
        32 * cT * Δlocal) + ∑' l : C 0, mass (.contact l) := by simp only [add_mul]; ac_rfl
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul' hMargin le_rfl) le_rfl) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
