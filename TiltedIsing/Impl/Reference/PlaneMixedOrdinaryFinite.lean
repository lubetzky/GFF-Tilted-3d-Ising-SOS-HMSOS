-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneMarkedRestartFinite
public import TiltedIsing.Impl.Reference.PlanePrescribedTrackRestart
import Mathlib.Tactic

/-! # Finite companion sector on a mixed ordinary calendar -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a chronological cut, use the actual incoming shifted family as
the seed of the common native suffix. Its finite companion mass and the
small ordinary budgets give finite mass on the mixed track. -/
theorem selectedPositionPlaneMixedPrefix_markedMass_lt_top_of_shifted
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2)
      (shifted : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)) (h : ℕ),
      let D := packet7C3SelectedChart P i
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let e k := if k < h then shifted k else entry k
      let X := nativePositionPlanePrescribedTrack base D 0 seed e
      let Y := nativePositionPlanePrescribedTrack base D 0 seed shifted
      let L := nativePositionTrackLabels base
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let mass (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) ((L k).2.degree m) κ ρ (R k) (R k) ((L k).2.directions m)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ k ≤ h, mass k 1 (Y k 1) < ⊤) →
      (∀ k ≥ h, mass k 0 (X k 0) < ⊤ ∧ ENNReal.ofReal θ * mass k 0 (X k 0) ≤ 1/2) →
      ∀ k, mass k 1 (X k 1) < ⊤ := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hFinite⟩ := selectedPositionPlaneTrack_markedMass_lt_top_of_restartActivity P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hκcap hρ hGram i g w base seed shifted h D entry e X Y L R mass
    hz hBase hShift hOrd k
  have hEq (k : ℕ) (hk : k ≤ h) : X k = Y k :=
    nativePositionPlanePrescribedTrack_congr_prefix base D 0 seed e shifted k
      (fun q hq => ite_eq_left (hq.trans_le hk))
  by_cases hk : k ≤ h
  · rw [hEq k hk]
    exact hShift k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (by omega : h ≤ k)
  let cut := L h
  let U := X h
  let Z := nativePositionPlaneTrack cut D g w h U
  let M (n : ℕ) (q : Fin 2) :=
    nativeJetPlaneFamilyMass (m := q.val) ((nativePositionTrackLabels cut n).2.degree q)
      κ ρ (R (h+n)) (R (h+n)) ((nativePositionTrackLabels cut n).2.directions q) (Z n q)
  have hMass (n : ℕ) (q : Fin 2) : M n q = mass (h+n) q (X (h+n) q) := by
    let carrier := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
    let read (a : carrier) :=
      nativeJetPlaneFamilyMass (a.1.2.degree q) κ ρ (R (h+n)) (R (h+n)) (a.1.2.directions q) (a.2 q)
    have hEntries : (fun k => e (h+k)) =
        (fun k => (nativeStepRatio D g (h+k), nativeDivisor D g (h+k+1),
          nativePositionPrescribedContacts D g w (h+k+1))) := by
      funext k
      exact ite_eq_right (by omega)
    have hRestart := nativePositionPlanePrescribedTrack_restart base D 0 seed e h n
    dsimp only at hRestart
    rw [Nat.zero_add, hEntries,
      nativePositionPlanePrescribedTrack_eq_native (nativePositionTrackLabels base h) D g w h
        (nativePositionPlanePrescribedTrack base D 0 seed e h) n] at hRestart
    exact congrArg read hRestart
  rw [← hMass]
  exact hFinite κ hκ hκcap ρ hρ hGram i g w h cut U
    (nativePositionTrackLabels_directions_length_le_two base hBase h) n
    (fun k _ => hz (h+k))
    (fun k _ => by
      change M k 0 < ⊤ ∧ ENNReal.ofReal θ * M k 0 ≤ 1/2
      rw [hMass]
      exact hOrd _ (by omega))
    (by change M 0 1 < ⊤; rw [hMass, Nat.add_zero, hEq h le_rfl]; exact hShift h le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
