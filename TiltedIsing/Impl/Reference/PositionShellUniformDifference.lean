-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellDifferenceBudget
import TiltedIsing.Impl.Reference.PositionShellCarryDifference
import TiltedIsing.Impl.Reference.PositionShellUnaryDifference
import TiltedIsing.Impl.Reference.PositionTorusConnectedDifference
import Mathlib.Tactic

/-! # Uniform constants for the signed torus shell difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The complete signed shell difference has constants at each fixed depth
that precede the coupling and the period. The outgoing divisor is
charged using the bound already present in the carry guard. -/
theorem selectedPositionTorusShellDifference_le_uniform_of_activity_and_degreeReserves
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) (κ ρ A A₀ A₁ a : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ → 0 < A →
      0 < A₀ → 0 < A₁ → 0 < a → a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      ∃ K K' : ℝ≥0∞, K < ⊤ ∧ K' < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ (m : Fin 2) := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      let Au (m : Fin 2) := if m = 0 then A₀ else A₁
      (∀ m, ζ m ≠ 0 ∧ ‖(ζ m)⁻¹ * d m‖ ≤ 2 ∧ ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + 4*Real.sqrt Γ ≤ A ∧
        A * Real.sqrt ‖d m‖ ≤ ρ ∧ Au m * Real.sqrt ‖d m‖ ≤ ρ ∧
        ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + Au m/4 ≤ Au m ∧ Γ ≤ (Au m/4)^2) →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U V : NativePositionWords labels),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      let spatial (m : Fin 2) (l : I m)
          (Y : VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂Y.variation
      (∀ m l, spatial m l (U m l) < ⊤) → (∀ m l, spatial m l (V m l) < ⊤) →
      let mass (m : Fin 2) (b : ℝ)
          (Y : ∀ l : I m, VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        nativeJetFamilyMass (labels.degree m) (T L) κ b R R (labels.directions m) Y
      let Δ (m : Fin 2) := mass m ρ (U m - V m)
      let price (m : Fin 2) (l : I m)
          (Y : VectorMeasure ((Fin (labels.degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ A R R (labels.directions m l) (d m ^ (labels.degree m l/2) • Y)
      let E (m : Fin 2) := ∑' l, max (price m l (U m l)) (price m l (V m l))
      (∀ m, E m < ⊤) → ENNReal.ofReal θ * E 0 ≤ 1/2 →
      let rows (Y : NativePositionWords labels) := nativePositionShellRowsT_withContacts labels D g j L Y
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      ∀ m, nativeJetFamilyMass (new.degree m) (T L) κ ρ (R/2) (R/2)
        (new.directions m) (rows U m - rows V m) ≤ K * Δ m + K' * E m * Δ 0 := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := nativePositionShellRowsT_unary_differenceMass_le P
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hConn⟩ :=
    selectedPositionTorusConnectedSeries_differenceMass_of_activity P
  obtain ⟨θt, Γt, κt, hθt, hΓt, hκt, hContact⟩ :=
    selectedPositionTorusShellContactMass_difference_le_of_activity P
  let θ := max θc θt
  let Γ := max Γu (max Γc Γt)
  let κ₀ := min κu (min κc κt)
  have hΓ : 1 ≤ Γ := hΓu.trans (le_max_left _ _)
  have hΓc' : Γc ≤ Γ := (le_max_left _ _).trans (le_max_right _ _)
  have hΓt' : Γt ≤ Γ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨θ, Γ, κ₀, hθc.trans_le (le_max_left _ _), hΓ, lt_min hκu (lt_min hκc hκt), ?_⟩
  intro j κ ρ A A₀ A₁ a hκ hκcap hρ hA hA₀ hA₁ ha hResT hGramT hTreeT
  let r : ℝ := ((2 : ℝ)^j)⁻¹
  let unaryWeight (m : Fin 2) := if m = 0 then A₀ else A₁
  let trimCost := ENNReal.ofReal (nativePositionTorusTrimCost κ)
  let contactCost (m : Fin 2) (x : ℝ) :=
    4 * (24 * (1 + 2 * ENNReal.ofReal (1/r))) *
      ENNReal.ofReal ((min ((x * Real.sqrt r)^2) ((x * Real.sqrt r)^4) * min 1 r)⁻¹) *
        ENNReal.ofReal (r^2/r^m.val)
  let weight (m : Fin 2) := ENNReal.ofReal (∑ l : NativePositionLocalLabel m,
    nativeJetContactWeight m.val ρ (r/2) (nativePositionLocalWordLabels.directions m l))
  let diag (m : Fin 2) := 32 * trimCost +
    ENNReal.ofReal (512*Γu/(unaryWeight m)^2 * nativePositionTorusTrimCost κ) + 8 * trimCost * 4 +
    weight m * (contactCost m A + contactCost m a * ENNReal.ofReal (16*Γt/A^2) + contactCost m a * 4)
  let cross (m : Fin 2) := (8 * trimCost + weight m * contactCost m a) * (32 * ENNReal.ofReal θ)
  let K := max (diag 0) (diag 1)
  let K' := max (cross 0) (cross 1)
  have hK : K < ⊤ := by
    unfold K diag trimCost weight contactCost
    finiteness
  have hK' : K' < ⊤ := by
    unfold K' cross trimCost weight contactCost
    finiteness
  refine ⟨K, K', hK, hK', ?_⟩
  intro i g D R T hz d ζ Au hGuards L hL _ _ _ I labels U V hDirs spatial hU hV mass Δ price E hE hSmall rows new m
  let charge (n : Fin 2) (x : ℝ) :=
    (max ‖(ζ n)⁻¹‖ₑ ‖(ζ n)⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((x * Real.sqrt R)^2) ((x * Real.sqrt R)^4) * min 1 R)⁻¹)) *
        ENNReal.ofReal (R^2/R^n.val)
  have hChargeCap (x : ℝ) : charge m x ≤ contactCost m x := by
    have hInv : ‖(ζ m)⁻¹‖ₑ ≤ 2 := by
      by_cases hm : m = 0
      · have h := (hGuards m).2.1
        simp only [d, ite_eq_left hm, mul_one] at h
        rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
        exact ENNReal.ofReal_le_ofReal h
      · simp [ζ, hm]
    have hSq : ‖(ζ m)⁻¹ ^ (2 : ℕ)‖ₑ ≤ 4 := by
      rw [enorm_pow]
      exact (pow_le_pow_left' hInv 2).trans_eq (by norm_num)
    have hMax := max_le ((hInv.trans (by norm_num)) : ‖(ζ m)⁻¹‖ₑ ≤ 4) hSq
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' hMax le_rfl) le_rfl) le_rfl
  let kinetic := nativePositionKineticContacts D g (j+1)
  let amp (Y : NativePositionWords labels) (n : Fin 2) (l : NativePositionLocalLabel n) :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y n l - kinetic n l
  let Δa (n : Fin 2) := ∑' l, price n l (U n l - V n l)
  obtain ⟨hζ, hDiv, hTree, _, hCharge, hReserveU, hGramU⟩ := hGuards m
  have hAu : 0 < Au m := by dsimp [Au]; split <;> assumption
  have hCapU : κ ≤ κu := hκcap.trans (min_le_left _ _)
  have hCapC : κ ≤ κc := hκcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCapT : κ ≤ κt := hκcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTreeC : ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + 4*Real.sqrt Γc ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓc') (by norm_num : (0 : ℝ) ≤ 4))).trans hTree
  have hTreeT' : a + 4*Real.sqrt Γt ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hΓt') (by norm_num : (0 : ℝ) ≤ 4))).trans hTreeT
  have hθc' : ENNReal.ofReal θc ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hθt' : ENNReal.ofReal θt ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hPrice (n : Fin 2) : Δa n ≤ Δ n :=
    nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree n) (labels.even n)
      (labels.directions n) (T L) κ R A ρ hA.le (d n) (hGuards n).2.2.2.1 (U n - V n)
  have hPriceU :
      mass m (Au m) (fun l => d m ^ (labels.degree m l/2) • (U m l - V m l)) ≤ Δ m :=
    nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree m) (labels.even m)
      (labels.directions m) (T L) κ R (Au m) ρ hAu.le (d m) hCharge (U m - V m)
  have hFour : 8 * (ENNReal.ofReal θ * E 0) ≤ 4 := by
    calc
      _ ≤ 8 * (1/2 : ℝ≥0∞) := mul_le_mul' le_rfl hSmall
      _ = _ := by
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, one_div, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have hNonlinear (α : ℝ≥0∞) (hα : α ≤ ENNReal.ofReal θ) :
      32 * α * E m * Δa 0 + 8 * α * E 0 * Δa m ≤
        32 * ENNReal.ofReal θ * E m * Δ 0 + 4 * Δ m := by
    apply add_le_add
    · exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hα) le_rfl) (hPrice 0)
    · rw [mul_assoc (8 : ℝ≥0∞) α (E 0)]
      exact mul_le_mul' ((mul_le_mul' le_rfl (mul_le_mul' hα le_rfl)).trans hFour) (hPrice m)
  have hCarry := nativePositionShellRowsT_carry_differenceMass_le_of_divisorGuard labels
    nativePositionLocalWordLabels D g j L κ ρ U V (amp U) (amp V) m hκ hρ.le hDiv (hU m) (hV m)
  have hUnary' := hUnary i g j hz hL κ hκ hCapU labels nativePositionLocalWordLabels m
    U V (amp U) (amp V) ρ (Au m) hρ.le hAu hReserveU ((le_max_left _ _).trans hGramU)
    (hDirs m) (hU m) (hV m)
  have hConn' := hConn i g j hz hL κ hκ hCapC labels U V hDirs m ρ A hρ hζ hTreeC hU hV
    ((mul_le_mul' hθc' le_rfl).trans hSmall)
  have hConn'' := nativePositionShellRowsT_connected_differenceMass_le labels
    nativePositionLocalWordLabels D g j L κ ρ U V (amp U) (amp V) m
  have hContact' := hContact i g j hz hL κ hκ hCapT labels U V kinetic ρ a A ha hA
    hResT (hΓt'.trans hGramT) hTreeT' hDirs hU hV hE ((mul_le_mul' hθt' le_rfl).trans hSmall) m
  change nativeJetFamilyMass (new.degree m) (T L) κ ρ (R/2) (R/2)
    (new.directions m) (nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L U (amp U) m -
      nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L V (amp V) m) ≤ _
  rw [nativePositionShellRowsT_differenceMass_eq]
  refine (add_le_add (add_le_add (add_le_add hCarry
    (hUnary'.trans (mul_le_mul' le_rfl hPriceU)))
    (hConn''.trans (hConn'.trans (mul_le_mul' le_rfl (hNonlinear _ hθc')))))
    (hContact'.trans (mul_le_mul' le_rfl (add_le_add (add_le_add (mul_le_mul' le_rfl (hPrice m))
      (mul_le_mul' le_rfl (hPrice m))) (mul_le_mul' le_rfl (hNonlinear _ hθt')))))).trans ?_
  have hDiag : diag m ≤ K := by
    refine Fin.cases (motive := fun n => diag n ≤ K) (le_max_left _ _) ?_ m
    intro n
    have hn : n = 0 := Subsingleton.elim _ _
    subst n
    exact le_max_right _ _
  have hCross : cross m ≤ K' := by
    refine Fin.cases (motive := fun n => cross n ≤ K') (le_max_left _ _) ?_ m
    intro n
    have hn : n = 0 := Subsingleton.elim _ _
    subst n
    exact le_max_right _ _
  refine le_trans ?_ (add_le_add (mul_le_mul' hDiag le_rfl) (mul_le_mul' (mul_le_mul' hCross le_rfl) le_rfl))
  let off := 32 * ENNReal.ofReal θ * E m * Δ 0
  let capped := 32 * trimCost * Δ m +
    ENNReal.ofReal (512*Γu/(Au m)^2 * nativePositionTorusTrimCost κ) * Δ m +
    8 * trimCost * (off + 4 * Δ m) +
    weight m * (contactCost m A * Δ m + contactCost m a * ENNReal.ofReal (16*Γt/A^2) * Δ m +
      contactCost m a * (off + 4 * Δ m))
  refine le_trans (b := capped) ?_ (le_of_eq ?_)
  · exact add_le_add (add_le_add (add_le_add le_rfl le_rfl) le_rfl)
      (mul_le_mul' le_rfl (add_le_add (add_le_add
        (mul_le_mul' (hChargeCap A) le_rfl)
        (mul_le_mul' (mul_le_mul' (hChargeCap a) le_rfl) le_rfl))
        (mul_le_mul' (hChargeCap a) le_rfl)))
  unfold capped
  unfold diag cross off
  simp only [mul_add, add_mul]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
