-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryReservedSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPreparedVacuumBridge
import Mathlib.Tactic

/-! # Uniform numerical closure of the ordinary prepared budget -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A large degree weight pays the proper unary loss. A small total
activity pays the connected loss and makes the vacuum series summable.
The same two choices work at every depth and cutoff. -/
theorem finiteWindowOrdinaryReservedBudget_exists
    (κ Γ θ ρmin : ℝ) (hΓ : 0 ≤ Γ) (hθ : 0 ≤ θ) (C : ℝ≥0∞) (hC : C < ⊤) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρmin ≤ ρ ∧ 16 * Real.sqrt Γ ≤ ρ ∧ 0 < ε ∧
      ∀ M : ℝ, 0 ≤ M → M ≤ ε →
      let B := ENNReal.ofReal (M/2)
      ENNReal.ofReal θ * (2 * (B+B)) ≤ (2 : ℝ≥0∞)⁻¹ ∧
      (51/100 : ℝ≥0∞) * B + 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        (ENNReal.ofReal (16*Γ/ρ^2) * (B+B) + C * ENNReal.ofReal θ * (2 * (B+B))^2) ≤ B := by
  let K := 32 * max 0 (nativePositionTorusTrimCost κ)
  have hK : 0 ≤ K := by positivity
  let ρ := max (max 1 ρmin) (max (16 * Real.sqrt Γ) (128*K*Γ))
  have hρ₁ : 1 ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  let D := 4*θ + 64*K*C.toReal*θ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨ρ,D⁻¹,hρ,(le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),inv_pos.mpr hD,?_⟩
  intro M hM hMε B
  have hBp : 0 ≤ M/2 := div_nonneg hM (by norm_num)
  have hBB : B + B = ENNReal.ofReal M := by
    dsimp [B]
    rw [← ENNReal.ofReal_add hBp hBp, add_halves]
  have hU : K * (16*Γ/ρ^2) ≤ 1/8 := by
    have hh : 128*K*Γ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
    have hs : ρ ≤ ρ^2 := by nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hρ₁)]
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hρ)]
    linarith [hh.trans hs]
  have hMD : M * D ≤ 1 := by
    have hh : M ≤ 1 / D := by rw [one_div]; exact hMε
    exact (le_div_iff₀ hD).mp hh
  have hV : θ * (2*M) ≤ 1/2 := by
    have hh : (4*θ)*M ≤ M*D := by
      rw [mul_comm M D]
      exact mul_le_mul_of_nonneg_right (by
        have h : 0 ≤ 64*K*C.toReal*θ := by positivity
        dsimp [D]
        linarith) hM
    linarith [hh.trans hMD]
  have hQ : K * (C.toReal * θ * (2*M)^2) ≤ M/16 := by
    have hh : (64*K*C.toReal*θ)*M ≤ M*D := by
      rw [mul_comm M D]
      exact mul_le_mul_of_nonneg_right (by
        have h : 0 ≤ 4*θ := by positivity
        dsimp [D]
        linarith) hM
    have hm := mul_le_mul_of_nonneg_right (hh.trans hMD) hM
    nlinarith
  have hU' := mul_le_mul_of_nonneg_right hU hM
  have h₂ : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hInv : (ENNReal.ofReal 2)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, one_div]
  have hTrim : 32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) = ENNReal.ofReal K := by
    calc
      _ = ENNReal.ofReal 32 * ENNReal.ofReal (max 0 (nativePositionTorusTrimCost κ)) := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
        norm_num
      _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm
  have hRate : (51/100 : ℝ≥0∞) = ENNReal.ofReal (51/100) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hUnary : 0 ≤ 16*Γ/ρ^2 := by positivity
  have hTwice : 0 ≤ 2*M := by positivity
  rw [hBB]
  constructor
  · rw [h₂, hInv, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hθ]
    exact ENNReal.ofReal_le_ofReal hV
  · have hUnaryEq : ENNReal.ofReal (16*Γ/ρ^2) * ENNReal.ofReal M =
        ENNReal.ofReal (16*Γ/ρ^2*M) := (ENNReal.ofReal_mul hUnary).symm
    have hFactor : C * ENNReal.ofReal θ = ENNReal.ofReal (C.toReal*θ) := by
      rw [ENNReal.ofReal_mul C.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
    have hConnected : C * ENNReal.ofReal θ * (2 * ENNReal.ofReal M)^2 =
        ENNReal.ofReal (C.toReal*θ*(2*M)^2) := by
      rw [hFactor, h₂, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_pow hTwice, ← ENNReal.ofReal_mul (mul_nonneg C.toReal_nonneg hθ)]
    rw [hUnaryEq,hConnected,hRate,hTrim,
      ← ENNReal.ofReal_add (mul_nonneg hUnary hM) (by positivity),
      ← ENNReal.ofReal_mul hK]
    change ENNReal.ofReal (51/100) * ENNReal.ofReal (M/2) + _ ≤ _
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 51/100),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change 51/100 * (M/2) + K * (16*Γ/ρ^2*M + C.toReal*θ*(2*M)^2) ≤ M/2
    nlinarith [hU', hQ]

/-- One budget works for every ordinary successor on the prepared table.
The local cap is on the signed contact after subtracting the actual
outgoing kinetic atom. The incoming vacuum supplies the outgoing vacuum. -/
theorem selectedFiniteWindowOrdinaryPreparedRows_succ_at_fixedBudget_of_contacts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ κ ρmin : ℝ, 0 < κ → κ ≤ κ₀ → ∃ ρ ε : ℝ, 0 < ρ ∧ ρmin ≤ ρ ∧ 0 < ε ∧
      ∀ M : ℝ, 0 ≤ M → M ≤ ε →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (v : ∀ y : SectorWord 0, VM y.1 0),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let c := packet7InitialRadius w.D
      let R := ((2 : ℝ)^j)⁻¹
      let T := c/2*L
      let z' := zAt w g (j+1)
      let V := packet9PilotAmplitudeHistory w g J 0
      let labels := nativePositionLocalWordLabels
      let B := ENNReal.ofReal (M/2)
      ‖zAt w g j‖ ≤ 1/2 → 1 ≤ R*L → 1 < R*T → ‖(1+z')⁻¹‖ ≤ 201/200 →
      irModes c L ⊆ irModes (gmt20NativeUVRadius N) L →
      FiniteWindowOrdinaryPreparedRows w g J κ ρ j B B v →
      scalarPart (V j) ≠ 0 →
      nativeJetFamilyMassAt (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
        (fun l => VectorMeasure.dirac 0
          (finiteWindowGroupedOrdinaryRestoredAmplitude w g j (finiteWindowOrdinaryAsPlaneWords v) l -
            finiteWindowKineticContacts z' 0 l)) ≤ B →
      ∃ v', FiniteWindowOrdinaryPreparedRows w g J κ ρ (j+1) B B v' ∧
        scalarPart (V (j+1)) ≠ 0 := by
  obtain ⟨θs, Γs, κ₀, C, hθs, hΓs, hκ₀, hC, HS⟩ :=
    selectedFiniteWindowOrdinaryPreparedRows_succ_of_reservedInput_and_contacts P
  obtain ⟨Γv, θv, hΓv, hθv, HV⟩ :=
    selectedFiniteWindowPreparedVacuumLog_summable_of_ordinaryPreparedRows P
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ ρmin hκ hCap
  let Γ := max Γs Γv
  let θ := max θs θv
  have hΓ : 0 ≤ Γ := zero_le_one.trans (hΓs.trans (le_max_left _ _))
  have hθ : 0 ≤ θ := hθs.le.trans (le_max_left _ _)
  obtain ⟨ρ,ε,hρ,hρmin,hρΓ,hε,H⟩ :=
    finiteWindowOrdinaryReservedBudget_exists κ Γ θ ρmin hΓ hθ C hC
  refine ⟨ρ,ε,hρ,hρmin,hε,?_⟩
  intro M hM hMε i g j L hL N J v w c R T z' V labels B hz hSize hRT hDiv hModes hv hVac hContact
  have hρs : 16 * Real.sqrt Γs ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γs Γv)) (by norm_num)).trans hρΓ
  have hρv : 16 * Real.sqrt Γv ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γs Γv)) (by norm_num)).trans hρΓ
  have hθs' : ENNReal.ofReal θs ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_left ..)
  have hθv' : ENNReal.ofReal θv ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_right ..)
  obtain ⟨hSmall,hBranches⟩ := H M hM hMε
  have hB : B < ⊤ := ENNReal.ofReal_lt_top
  have hE : B+B ≤ 2 * (B+B) := by
    calc B+B = 1 * (B+B) := by rw [one_mul]
         _ ≤ _ := mul_le_mul' (by norm_num) le_rfl
  have hLog := HV i g j hL N κ ρ J B B v hκ.le hρ hρv hz hSize hB hB
    ((mul_le_mul' hθv' hE).trans hSmall) hv
  refine HS i g j L hL N κ ρ J B B B B v hκ hCap hρ hρs hz hSize hRT hDiv
    hB hB hB hB hModes hv hVac hLog ((mul_le_mul' hθs' le_rfl).trans hSmall) ?_ hContact
  refine le_trans ?_ hBranches
  gcongr
  exact le_max_left _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
