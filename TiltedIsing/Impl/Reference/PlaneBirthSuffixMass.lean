-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthSuffixMemory
import TiltedIsing.Impl.Reference.PlaneShellZeroExtension
import Mathlib.Tactic

/-! # Absolute marked mass on the native suffix of a mixed birth track -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- After the birth, a native suffix of a mixed calendar propagates the
absolute marked mass from the actual cut words at the centered rate.
The initial cut mass is the only marked mass input. -/
theorem selectedPositionPlaneBirthTrackOn_markedSuffixMass_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t m v : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U : ∀ j, NativePositionWords (L j).2) (z : ℕ → ℂ) (a : ℂ),
      let X := nativePositionPlaneBirthTrackOn L D χ t U z a
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let mass (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass ((A k).2.degree q) κ ρ (R k) (R k) ((A k).2.directions q) (X k q)
      0 < m → mass m 1 < ⊤ →
      (∀ k, m ≤ k → k < m+v →
        z (t+k) = nativeStepRatio D g (t+k) ∧ ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      (∀ k, m ≤ k → k < m+v → ∀ q l p, ((A k).2.directions q l p).length ≤ 2) →
      (∀ k, m ≤ k → k < m+v → mass k 0 < ⊤ ∧
        ENNReal.ofReal θ * mass k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          mass k 0 ≤ 1/100) →
      mass (m+v) 1 ≤ ENNReal.ofReal (decay (7/8))^v * mass m 1 := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionPlaneMarkedShell_contract_of_commonOrdinary P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g L χ t m v D U z a X A R mass hm hCut hSchedule hDirs hAct
  let rate := ENNReal.ofReal (decay (7/8))
  have hNext (k : ℕ) (hkm : m ≤ k) (hkv : k < m+v) (hf : mass k 1 < ⊤) :
      mass (k+1) 1 ≤ rate * mass k 1 := by
    let B := (A k).2
    let Y : NativePositionWords B := fun q =>
      Fin.cases (motive := fun q => ∀ l : (A k).1 q,
        VectorMeasure ((Fin (B.degree q l) ⊕ Fin q.val) → ℝ × ℝ) ℂ)
        (X k 0) (fun _ _ => 0) q
    let rows := nativePositionShellRowsP B nativePositionLocalWordLabels D g (t+k)
    let contacts : ∀ n, NativePositionLocalLabel n → ℂ := fun _ _ => 0
    have hY : Y 1 = 0 := rfl
    have hZero : rows Y contacts 1 = 0 := by
      funext l
      cases l with
      | carry i b =>
        exact nativePositionShellRowsP_carry_eq_zero_of_input B nativePositionLocalWordLabels
          D g (t+k) Y contacts i b (congrFun hY i)
      | wick r p K hK b =>
        exact nativePositionShellRowsP_wick_eq_zero_of_input B nativePositionLocalWordLabels
          D g (t+k) Y contacts p K hK b 0 (congrFun hY (p 0))
      | contact l =>
        change VectorMeasure.dirac _ (0 : ℂ) = 0
        simp
    have hRel (l : (A k).1 1) (hl : ¬ NativePositionIrrelevantLabel B 1 l) :
        X k 1 l = Y 1 l := by
      rw [hY]
      cases k with
      | zero => omega
      | succ j =>
        exact nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant L D χ t j U z a l hl
    have hFin q : mass k q < ⊤ := by
      fin_cases q
      · exact (hAct k hkm hkv).1
      · exact hf
    have hFinY (q : Fin 2) :
        nativeJetPlaneFamilyMass (B.degree q) κ ρ (R k) (R k) (B.directions q) (Y q) < ⊤ := by
      fin_cases q
      · exact hFin 0
      · change nativeJetPlaneFamilyMass (B.degree 1) κ ρ (R k) (R k) (B.directions 1) (Y 1) < ⊤
        rw [hY]
        simp [nativeJetPlaneFamilyMass]
    obtain ⟨hz, hg⟩ := hSchedule k hkm hkv
    have h := hStep κ ρ hκ hcap hρ hGram hUnary i g (t+k) hg B nativePositionLocalWordLabels
      (X k) Y contacts (hDirs k hkm hkv) hFin hFinY rfl hRel (hAct k hkm hkv).2.1
      (hAct k hkm hkv).2.2
    change nativeJetPlaneFamilyMass _ κ ρ _ _ _ (rows (X k) contacts 1 - rows Y contacts 1) ≤
      rate * nativeJetPlaneFamilyMass _ κ ρ _ _ _ (X k 1 - Y 1) at h
    rw [hZero, hY, sub_zero, sub_zero] at h
    have hRadius : R (k+1) = R k / 2 := by
      simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
      ring
    dsimp only [mass, X]
    rw [hRadius, nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k U z a hz]
    exact h
  have hBound (q : ℕ) (hq : q ≤ v) : mass (m+q) 1 ≤ rate^q * mass m 1 := by
    induction q with
    | zero => simp
    | succ q ih =>
      have hp := ih (by omega)
      have hf := hp.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hCut)
      rw [← Nat.add_assoc, pow_succ, mul_comm (rate^q), mul_assoc]
      exact (hNext (m+q) (by omega) (by omega) hf).trans (mul_le_mul' le_rfl hp)
  exact hBound v le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
