-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Finite marked variation at each receiving depth -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The marked rows have finite mass at each depth of a guarded plane
track with small ordinary activity. Each prescribed contact is a finite atom. -/
theorem selectedPositionPlaneTrack_markedMass_lt_top_of_prefixActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
        let D := packet7C3SelectedChart P i
        let labels (j : ℕ) := (nativePositionTrackLabels base j).2
        let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
        let U := nativePositionPlaneTrack base D g w 0 seed
        let mass (j : ℕ) (m : Fin 2) := nativeJetPlaneFamilyMass ((labels j).degree m)
          κ ρ (R j) (R j) ((labels j).directions m) (U j m)
        (∀ m l k, (base.2.directions m l k).length ≤ 2) →
        ∀ J, (∀ j < J, ‖nativeStepRatio D g j‖ ≤ 1/201) →
        (∀ j < J, mass j 0 < ⊤ ∧ ENNReal.ofReal θ * mass j 0 ≤ 1/2) →
        mass 0 1 < ⊤ → mass J 1 < ⊤ := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneShell_sourceRemainder_step P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ i g w base seed D labels R U mass hDirs J hz hOrd hSeed
  induction J with
  | zero => exact hSeed
  | succ j ih =>
    have hMarked := ih (fun k hk => hz k (hk.trans (Nat.lt_succ_self j)))
      (fun k hk => hOrd k (hk.trans (Nat.lt_succ_self j)))
    have hRatio := hz j (Nat.lt_succ_self j)
    have hBudget := hOrd j (Nat.lt_succ_self j)
    have hWin (m : Fin 2) :
        ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(U j m l).variation) < ⊤ := by
      apply nativePositionPlane_integral_lt_top_of_mass (labels j) κ ρ (R j) hρ (by positivity)
      rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
      refine Fin.cases (motive := fun m => mass j m < ⊤) hBudget.1 ?_ m
      intro l
      have : l = 0 := Fin.eq_zero l
      subst l
      exact hMarked
    have hz' : ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 := by
      rw [nativeDivisor_eq_one_add_stepRatio]
      exact norm_inv_one_add_le_of_small (hRatio.trans (by norm_num))
    have hR : R (j+1) = R j / 2 := by
      simp [R, pow_succ, div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
    have ha : 0 < R j / 2 := by dsimp [R]; positivity
    let a := nativePositionPrescribedContacts D g w (j+1)
    let X := nativePositionPlaneIrrelevantMass (labels j) κ ρ (R j) 1 (U j)
    let Y := nativePositionPlaneRelevantMass (labels j) κ ρ (R j) 1 (U j)
    let E := mass j 0
    have hXY : X + Y < ⊤ := by
      rw [show X + Y = mass j 1 from
        (nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant (labels j) κ ρ (R j) 1 (U j)).symm]
      exact hMarked
    have hX : X < ⊤ := le_self_add.trans_lt hXY
    have hY : Y < ⊤ := le_add_self.trans_lt hXY
    have hE : E < ⊤ := hBudget.1
    have hSmall := hBudget.2
    change ENNReal.ofReal θ * nativeJetPlaneFamilyMass _ κ ρ _ _ _ _ ≤ 1/2 at hSmall
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at hSmall
    obtain ⟨hI, -, hRel⟩ := hStep i g j (hRatio.trans (by norm_num)) hz' κ hκ hcap ρ hρ hρΓ
      (labels j) (U j) a (nativePositionTrackLabels_directions_length_le_two base hDirs j)
      hWin hSmall
    rw [nativePositionPrescribedMarkedContacts_planeMass D g w (j+1) κ ρ _ ha] at hRel
    change nativeJetPlaneFamilyMass ((labels (j+1)).degree 1) κ ρ (R (j+1)) (R (j+1))
      ((labels (j+1)).directions 1) (U (j+1) 1) < ⊤
    rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant, hR]
    simp only [U, labels, nativePositionPlaneTrack, nativePositionTrackLabels, Nat.zero_add]
    apply ENNReal.add_lt_top.mpr
    refine ⟨hI.trans_lt ?_, hRel.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top)⟩
    have hEeq : nativePositionPlaneIrrelevantMass (labels j) κ ρ (R j) 0 (U j) +
        nativePositionPlaneRelevantMass (labels j) κ ρ (R j) 0 (U j) = E :=
      (nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant (labels j) κ ρ (R j) 0 (U j)).symm
    rw [hEeq]
    change (3/5 : ℝ≥0∞) * X + 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * Y +
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) * (X + Y) +
      64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * (X + Y) * E < ⊤
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hXY⟩, ?_⟩
    · exact ENNReal.mul_lt_top (ENNReal.div_lt_top (by norm_num) (by norm_num)) hX
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) hY
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) hXY) hE

/-- The marked rows have finite mass at each depth of a guarded plane
track with small ordinary activity. Each prescribed contact is a finite atom. -/
theorem selectedPositionPlaneTrack_markedMass_lt_top_of_ordinaryActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
        let D := packet7C3SelectedChart P i
        let labels (j : ℕ) := (nativePositionTrackLabels base j).2
        let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
        let U := nativePositionPlaneTrack base D g w 0 seed
        let mass (j : ℕ) (m : Fin 2) := nativeJetPlaneFamilyMass ((labels j).degree m)
          κ ρ (R j) (R j) ((labels j).directions m) (U j m)
        (∀ m l k, (base.2.directions m l k).length ≤ 2) →
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
        (∀ j, mass j 0 < ⊤ ∧ ENNReal.ofReal θ * mass j 0 ≤ 1/2) →
        mass 0 1 < ⊤ → ∀ j, mass j 1 < ⊤ := by
  obtain ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,hPrefix⟩ := selectedPositionPlaneTrack_markedMass_lt_top_of_prefixActivity P
  refine ⟨θ,Γ,κ₀,hθ,hΓ,hκ₀,?_⟩
  intro κ hκ hcap ρ hρ hρΓ i g w base seed D labels R U mass hDirs hz hOrd hSeed j
  exact hPrefix κ hκ hcap ρ hρ hρΓ i g w base seed hDirs j
    (fun k _ => hz k) (fun k _ => hOrd k) hSeed

end TiltedIsing.Impl.Reference.Packet7R1
