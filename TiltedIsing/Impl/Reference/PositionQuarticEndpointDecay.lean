-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneOrdinaryDifferenceStep
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Plane endpoint difference along a finite prescribed prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- After the first shell the relevant labels agree. The difference of
the prepared actual and pure tracks contracts through any guarded prefix.
The bound at depth one prices the difference of the prepared endpoints. -/
theorem selectedPositionPlaneTrack_differenceMass_le_of_prefixGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ M : ℝ≥0∞, M < ⊤ → ENNReal.ofReal θ * M ≤ 1/2 →
    320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * M ≤ 1/25 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed pure : NativePositionWords base.2) (J : ℕ),
      let D := packet7C3SelectedChart P i
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let U := nativePositionPlaneTrack base D g w 0 seed
      let V := nativePositionPlaneTrack base D g w 0 pure
      let mass (j : ℕ) (Y : NativePositionWords (labels j)) :=
        nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
          ((labels j).directions 0) (Y 0)
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ j ≤ J, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j ≤ J, ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200) →
      (∀ j ≤ J, mass j (U j) + mass j (V j) ≤ M) →
      (∀ j ≤ J, ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(U j 1 l).variation) < ⊤) →
      (∀ j ≤ J, ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(V j 1 l).variation) < ⊤) →
      ∀ B : ℝ≥0∞, mass 1 (U 1 - V 1) ≤ B →
      ∀ j ≤ J, mass (j+1) (U (j+1) - V (j+1)) ≤ B * ENNReal.ofReal (decay (3/4))^j := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionPlaneOrdinaryShell_differenceMass_le.{0} P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ hκ hκcap ρ hρ hΓρ hTrim M hM hSmall hCouple i g w base seed pure J
    D labels R U V mass hBase hz hDiv hActivity hU hV B hB j
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  have hWeight (k : ℕ) (Y : NativePositionWords (labels k)) (hY : mass k Y ≤ M)
      (hMarked : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R k • x) ∂(Y 1 l).variation) < ⊤)
      (m : Fin 2) (l : (nativePositionTrackLabels base k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R k • x) ∂(Y m l).variation) < ⊤ := by
    refine Fin.cases (motive := fun m => ∀ l : (nativePositionTrackLabels base k).1 m,
      (∫⁻ x, referencePlanar_steinerWeight κ (R k • x) ∂(Y m l).variation) < ⊤) ?_ ?_ m l
    · apply nativePositionPlane_integral_lt_top_of_mass (labels k) κ ρ (R k) hρ
        (inv_pos.mpr (pow_pos zero_lt_two _)) 0 Y
      rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
      exact hY.trans_lt hM
    · intro m
      have hm : m = 0 := Fin.eq_zero m
      subst m
      exact hMarked
  have hRate : (51/100 : ℝ≥0∞) + 1/25 + 1/25 ≤ ENNReal.ofReal (decay (3/4)) := by
    calc
      _ = ENNReal.ofReal ((51/100 : ℝ) + 1/25 + 1/25) := by
        rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100),
          ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 25)]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by convert smallDisc_carry_add_margin_le_decay using 1 <;> norm_num)
  induction j with
  | zero => intro _; simpa using hB
  | succ j ih =>
    intro hj
    let t := j+1
    let E := ∑' l, max
      (nativePositionPlaneLabelMass κ ρ (R t) ((labels t).directions 0 l) (U t 0 l))
      (nativePositionPlaneLabelMass κ ρ (R t) ((labels t).directions 0 l) (V t 0 l))
    have ht : E ≤ M := by
      refine le_trans ?_ (hActivity t hj)
      simp only [E, mass, nativeJetPlaneFamilyMass, ← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun _ => max_le le_self_add le_add_self
    have hRelevant (l : (nativePositionTrackLabels base (j+1)).1 0)
        (hl : ¬ NativePositionIrrelevantLabel (labels (j+1)) 0 l) :
        U (j+1) 0 l = V (j+1) 0 l := by
      simp only [U, V, nativePositionPlaneTrack, zero_add]
      exact nativePositionShellRowsP_eq_on_relevant (labels j) nativePositionLocalWordLabels
        D g j (U j) (V j) (nativePositionPrescribedContacts D g w (j+1)) 0 l hl
    have h := hStep i g t (hz t hj) (hDiv t hj) κ hκ hκcap ρ hρ hΓρ
      (labels t) nativePositionLocalWordLabels (U t) (V t)
      (nativePositionPrescribedContacts D g w (t+1)) (hDirs t)
      (hWeight t (U t) (le_self_add.trans (hActivity t hj)) (hU t hj))
      (hWeight t (V t) (le_add_self.trans (hActivity t hj)) (hV t hj))
      hRelevant ((mul_le_mul' le_rfl ht).trans hSmall)
    have hCouple' : 320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
        ENNReal.ofReal θ * E ≤ 1/25 :=
      (mul_le_mul' le_rfl ht).trans hCouple
    have hContract : mass (t+1) (U (t+1) - V (t+1)) ≤
        ENNReal.ofReal (decay (3/4)) * mass t (U t - V t) := by
      have hh := h.trans (mul_le_mul'
        ((add_le_add (add_le_add le_rfl hTrim) hCouple').trans hRate) le_rfl)
      have hR' : R (t+1) = R t/2 := by simp [R, pow_succ, div_eq_mul_inv, mul_comm]
      simp only [mass, hR', labels, U, V, nativePositionPlaneTrack, nativePositionTrackLabels,
        zero_add, D, R, nativeJetPlaneFamilyMass, Pi.sub_apply] at hh ⊢
      exact hh
    exact hContract.trans ((mul_le_mul' le_rfl (ih (Nat.le_of_succ_le hj))).trans_eq
      (by rw [pow_succ]; ac_rfl))

end TiltedIsing.Impl.Reference.Packet7R1
