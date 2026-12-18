-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTrackRestart
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import Mathlib.Tactic

/-! # Ordinary mass along the chronological mixed plane prefixes -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The shifted prefix supplies the actual cut words of every chronological
mixture. The earlier calendar then propagates those words with its native
ordinary mass bound. The constants are uniform over the cut. -/
theorem selectedPositionPlaneMixedPrefix_ordinaryMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512 * Γ / ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B : ℝ, 0 ≤ Q → 0 ≤ B →
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2)
      (shifted : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)),
      let D := packet7C3SelectedChart P i
      let entry (k : ℕ) := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let L := nativePositionTrackLabels base
      let mass (k : ℕ) (U : NativePositionWords (L k).2) :=
        nativeJetPlaneFamilyMass ((L k).2.degree 0) κ ρ (R k) (R k) ((L k).2.directions 0) (U 0)
      ‖g‖ < d →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j, ‖((packet7C3NativeOrdinaryHistory D g).normalization j)⁻¹‖ ≤ 17/16) →
      (∀ j, ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j+1)).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) →
      (∀ k, mass k (nativePositionPlanePrescribedTrack base D 0 seed shifted k) ≤
        ENNReal.ofReal (B * ‖g‖)) →
      ∀ h k, mass k (nativePositionPlanePrescribedTrack base D 0 seed
        (fun j => if j < h then shifted j else entry j) k) ≤ ENNReal.ofReal (A * ‖g‖) := by
  obtain ⟨θ, Γ, κ₀, _, hΓ, hκ₀, hTrack⟩ :=
    selectedPositionPlaneTrack_ordinaryRemainder_le_upTo P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary Q B hQ hB
  obtain ⟨A, d, hA, hd, hSuffix⟩ := hTrack κ hκ hcap ρ hρ hGram hUnary Q B hQ hB
  refine ⟨max B (2*A), d, hA.trans_le (by
    have hh := le_max_right B (2*A)
    linarith), hd, ?_⟩
  intro i g w base seed shifted D entry R L mass hg hDirs hz hNorm hQuartic hShift h k
  let mixed (j : ℕ) := if j < h then shifted j else entry j
  let X := nativePositionPlanePrescribedTrack base D 0 seed mixed
  change mass k (X k) ≤ _
  have hCut (q : ℕ) (hq : q ≤ h) :
      X q = nativePositionPlanePrescribedTrack base D 0 seed shifted q :=
    nativePositionPlanePrescribedTrack_congr_prefix base D 0 seed mixed shifted q
      (fun j hj => ite_eq_left (hj.trans_le hq))
  by_cases hk : k ≤ h
  · rw [hCut k hk]
    exact (hShift k).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hk)
  let cut := L h
  let U := X h
  have hSeed : mass h U ≤ ENNReal.ofReal (B * ‖g‖) := by
    dsimp only [U]
    rw [hCut h le_rfl]
    exact hShift h
  have hSplit := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant cut.2 κ ρ (R h) 0 U
  change mass h U = _ at hSplit
  have hI := le_self_add.trans (hSplit.ge.trans hSeed)
  have hL := le_add_self.trans (hSplit.ge.trans hSeed)
  have hLater := hSuffix i g w h cut U n hg
    (nativePositionTrackLabels_directions_length_le_two base hDirs h)
    (fun q _ => hz (h+q)) (fun q _ => hNorm (h+q))
    (fun q _ => hQuartic (h+q)) hI hL n le_rfl
  let carrier := Σ labels : (Σ I : Fin 2 → Type, NativePositionWordLabels I),
    NativePositionWords labels.2
  let read (p : carrier) :=
    nativeJetPlaneFamilyMass (p.1.2.degree 0) κ ρ (R (h+n)) (R (h+n))
      (p.1.2.directions 0) (p.2 0)
  have hRestart : read ⟨nativePositionTrackLabels cut n,
        nativePositionPlaneTrack cut D g w h U n⟩ = mass (h+n) (X (h+n)) := by
    have hEntries : (fun q => mixed (h+q)) =
        (fun q => (nativeStepRatio D g (h+q), nativeDivisor D g (h+q+1),
          nativePositionPrescribedContacts D g w (h+q+1))) := by
      funext q
      exact ite_eq_right (by omega)
    have heq := nativePositionPlanePrescribedTrack_restart base D 0 seed mixed h n
    simp only [Nat.zero_add] at heq
    rw [hEntries, nativePositionPlanePrescribedTrack_eq_native] at heq
    exact congrArg read heq
  rw [← hRestart]
  dsimp only [read]
  rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
  refine (add_le_add hLater.1 hLater.2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (by rw [← two_mul]; exact le_max_right ..) (norm_nonneg _))

end TiltedIsing.Impl.Reference.Packet7R1
