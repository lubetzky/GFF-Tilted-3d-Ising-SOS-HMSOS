-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthSuffixMemory
public import TiltedIsing.Impl.Reference.Geometric
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.NativeColumnCarry
import Mathlib.Tactic

/-! # A source-path reserve for the actual centered birth family -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem plane_birthPath_rate_le :
    (3/5 : ℝ≥0∞) + 1/100 + 1/100 ≤ ENNReal.ofReal (decay (1/8)) := by
  have h (a : ℝ) (ha : 0 < a) : ENNReal.ofReal (1/a) = (ENNReal.ofReal a)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_one, one_div]
  have hNum : (3/5 : ℝ≥0∞) = ENNReal.ofReal (3/5 : ℝ) := by norm_num [ENNReal.ofReal_div_of_pos]
  have hHundred : (1/100 : ℝ≥0∞) = ENNReal.ofReal (1/100 : ℝ) := by
    rw [h 100 (by norm_num), ENNReal.ofReal_ofNat, one_div]
  rw [hNum, hHundred, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  have hPow := pow_le_pow_left₀ (decay_pos (1/8)).le hlt.le 8
  rw [decay_pow] at hPow
  norm_num at hPow

/-- On a native-ratio track with small ordinary activity the centered
marked words retain the source-path reserve. The initial family is the
birth atom, and at every positive lag its relevant rows vanish. -/
theorem selectedPositionPlaneBirthTrackOn_markedMass_le_sourcePath_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
        (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t n : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U : ∀ j, NativePositionWords (L j).2) (a : ℂ),
      let Y := nativePositionPlaneBirthTrackOn L D χ t U (nativeStepRatio D g) a
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let M (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass ((A k).2.degree q) κ ρ (R k) (R k) ((A k).2.directions q) (Y k q)
      (∀ k < n, ‖nativeStepRatio D g (t+k)‖ ≤ 1/201) →
      (∀ k < n, ∀ q l p, ((A k).2.directions q l p).length ≤ 2) →
      (∀ k < n, M k 0 < ⊤ ∧ ENNReal.ofReal θ * M k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          M k 0 ≤ 1/100) →
      M n 1 ≤ ENNReal.ofReal (decay (1/8))^n * M 0 1 := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneShell_sourceRemainder_step P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g L χ t n D U a Y A R M hz hDirs hAct
  let q := ENNReal.ofReal (decay (1/8))
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hSeed : M 0 1 < ⊤ := by
    let seedLabels := nativeSeedLabels (L t).2 χ
    change nativeJetPlaneFamilyMass (seedLabels.degree 1) κ ρ (R 0) (R 0)
      (seedLabels.directions 1) (nativePositionContactAtoms seedLabels (fun _ _ => a) 1) < ⊤
    let : Finite (nativeSeedIndex ((L t).1 0) 1) := (inferInstance : Finite PUnit.{1})
    exact nativePositionContactAtoms_plane_mass_lt_top seedLabels (fun _ _ => a) 1 κ ρ (R 0)
  have hNext (k : ℕ) (hk : k < n) (hMk : M k 1 < ⊤) : M (k+1) 1 ≤ q * M k 1 := by
    let B := (A k).2
    let Yk := Y k
    let x := nativePositionPlaneIrrelevantMass B κ ρ (R k) 1 Yk
    let y := nativePositionPlaneRelevantMass B κ ρ (R k) 1 Yk
    have hSum : M k 1 = x+y := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant _ _ _ _ _ _
    have hMass (m : Fin 2) : M k m < ⊤ := by
      fin_cases m
      · exact (hAct k hk).1
      · exact hMk
    have hWin (m : Fin 2) (l : (A k).1 m) :
        (∫⁻ z, referencePlanar_steinerWeight κ (R k • z) ∂(Yk m l).variation) < ⊤ :=
      nativePositionPlane_integral_lt_top_of_mass B κ ρ (R k) hρ (hR k) m Yk
        (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hMass m) l
    have hRel (l : (A k).1 1) (hl : ¬ NativePositionIrrelevantLabel B 1 l) :
        ∃ c, Yk 1 l = VectorMeasure.dirac 0 c := by
      cases k with
      | zero => exact ⟨a, rfl⟩
      | succ k =>
        exact ⟨0, (nativePositionPlaneBirthTrackOn_marked_succ_eq_zero_of_relevant
          L D χ t k U (nativeStepRatio D g) a l hl).trans (by simp)⟩
    have hAct' : ENNReal.ofReal θ * (nativePositionPlaneIrrelevantMass B κ ρ (R k) 0 Yk +
        nativePositionPlaneRelevantMass B κ ρ (R k) 0 Yk) ≤ 1/2 := by
      rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
      exact (hAct k hk).2.1
    obtain ⟨_, hIrrel, hLocal⟩ := hStep i g (t+k) ((hz k hk).trans (by norm_num))
      ((nativeDivisor_inv_norm_le_of_smallStepRatio D g (t+k) (hz k hk)).trans (by norm_num))
      κ hκ hcap ρ hρ hGram B Yk (fun _ _ => 0) (hDirs k hk) hWin hAct'
    have hRad : R (k+1) = R k / 2 := by
      simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
      ring
    change nativeJetPlaneFamilyMass ((A (k+1)).2.degree 1) κ ρ (R (k+1)) (R (k+1))
      ((A (k+1)).2.directions 1)
      (nativePositionPlaneBirthTrackOn L D χ t U (nativeStepRatio D g) a (k+1) 1) ≤ q * M k 1
    rw [hRad, nativePositionPlaneBirthTrackOn_marked_succ_of_ratio L D g χ t k U _ a rfl]
    let B' := nativePositionShellWordLabels B nativePositionLocalWordLabels
    let Z := nativePositionShellRowsP B nativePositionLocalWordLabels D g (t+k) Yk (fun _ _ => 0)
    change nativeJetPlaneFamilyMass (B'.degree 1) κ ρ (R k/2) (R k/2) (B'.directions 1) (Z 1) ≤ q * M k 1
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant B' κ ρ (R k/2) 1 Z]
    have hZero : nativeJetPlaneFamilyMass (nativePositionLocalWordLabels.degree 1) κ ρ
        (R k/2) (R k/2) (nativePositionLocalWordLabels.directions 1)
        (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0) 1) = 0 := by
      simp [nativeJetPlaneFamilyMass, nativePositionContactAtoms]
    refine (add_le_add (hIrrel hRel) (hLocal.trans_eq hZero)).trans ?_
    rw [add_zero]
    change (3/5 : ℝ≥0∞)*x +
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) * (x+y) +
      64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * (x+y) *
        (nativePositionPlaneIrrelevantMass B κ ρ (R k) 0 Yk +
          nativePositionPlaneRelevantMass B κ ρ (R k) 0 Yk) ≤ q * M k 1
    rw [← hSum, ← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    calc
      _ ≤ (3/5 : ℝ≥0∞) * M k 1 + (1/100) * M k 1 + (1/100) * M k 1 := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul' le_rfl (by rw [hSum]; exact le_self_add)
          · exact mul_le_mul' hUnary le_rfl
        · calc
            _ = (64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
                M k 0) * M k 1 := by
              change 64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
                M k 1 * M k 0 = _
              ac_rfl
            _ ≤ _ := mul_le_mul' (hAct k hk).2.2 le_rfl
      _ ≤ _ := by
        rw [← add_mul, ← add_mul]
        exact mul_le_mul' plane_birthPath_rate_le le_rfl
  have hBound (k : ℕ) (hk : k ≤ n) : M k 1 ≤ q^k * M 0 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      have hFin := (ih hk').trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hSeed)
      rw [pow_succ']
      exact (hNext k (by omega) hFin).trans ((mul_le_mul' le_rfl (ih hk')).trans_eq (by ac_rfl))
  exact hBound n le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
