-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrdinarySuffixDecay
import Mathlib.Tactic

/-! # Ordinary memory of a chronological replacement -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Adjacent cuts agree through the changed shell's incoming depth.
The first common shell pays for the change of contact atoms, after
which the ordinary difference decays along the native suffix. -/
theorem selectedPositionPlaneChronological_ordinaryDifference_le_of_injection
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2) (h : ℕ),
      let D := packet7C3SelectedChart P i
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let Y cut := nativePositionPlanePrescribedTrack base D 0 seed
        (fun k => if k < cut then entry (k+1) else entry k)
      let L := nativePositionTrackLabels base
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let mass (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((L k).2.degree m) κ ρ (R k) (R k) ((L k).2.directions m)
      let Δ k := mass k 0 (Y (h+1) k 0 - Y h k 0)
      let E k := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (Y (h+1) k 0 l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (Y h k 0 l))
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ k ≥ h+1, ∀ m, mass k m (Y (h+1) k m) < ⊤ ∧ mass k m (Y h k m) < ⊤) →
      (∀ k ≥ h+1, ENNReal.ofReal θ * E k ≤ 1/2 ∧
        320*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ*E k ≤ 1/100) →
      ∀ F : ℝ≥0∞, Δ (h+1) ≤ F →
      (∀ k ≤ h, Δ k = 0) ∧
      ∀ n, Δ (h+2+n) ≤ ENNReal.ofReal (decay (7/8))^n *
        (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)) * F := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hSuffix⟩ :=
    selectedPositionPlanePrescribedTrack_ordinaryDifference_le_of_commonSuffix P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hκcap hρ hGram hUnary i g w base seed h D entry Y L R mass Δ E
    hz hDirs hFin hAct F hInjection
  let e cut k := if k < cut then entry (k+1) else entry k
  constructor
  · intro k hk
    have hEq : Y (h+1) k = Y h k :=
      nativePositionPlanePrescribedTrack_congr_prefix base D 0 seed (e (h+1)) (e h) k
        (fun q hq => by simp only [e, ite_eq_left (hq.trans_le (Nat.le_succ_of_le hk)), ite_eq_left (hq.trans_le hk)])
    simp only [Δ, hEq, sub_self, mass, nativeJetPlaneFamilyMass, Pi.zero_apply,
      MeasureTheory.VectorMeasure.variation_zero, MeasureTheory.lintegral_zero_measure, mul_zero, tsum_zero]
  · intro n
    have h := hSuffix κ ρ hκ hκcap hρ hGram hUnary i g base (h+1) seed seed (e (h+1)) (e h)
      hz (fun k hk => ⟨nativePositionPrescribedContacts D g w (k+1), by simp only [e, ite_eq_right (not_lt_of_ge hk), entry, D],
        by simp only [e, ite_eq_right (not_lt_of_ge hk), ite_eq_right (not_lt_of_ge ((Nat.le_succ _).trans hk))]⟩)
      (nativePositionTrackLabels_directions_length_le_two base hDirs) hFin hAct n
    exact h.trans (mul_le_mul' le_rfl hInjection)

end TiltedIsing.Impl.Reference.Packet7R1
