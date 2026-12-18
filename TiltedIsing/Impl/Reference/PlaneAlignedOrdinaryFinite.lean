-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMixedOrdinaryFinite
public import TiltedIsing.Impl.Reference.PlaneShiftOrdinaryExtensions
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import TiltedIsing.Impl.Reference.PlanePrescribedTrackDilation
import Mathlib.Tactic

/-! # Finite companion masses on the actual aligned calendars -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Zero extension and halving give a finite companion sector for the
ordinary boundary comparison and every mixed prefix. The suffix uses
its actual shifted words at the cut. -/
theorem selectedPositionPlaneAlignedOrdinary_markedMass_lt_top_of_budgets
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      let U := nativePositionPlaneTrack base D g 1 0 seed
      let cut := nativePositionTrackLabels base 1
      let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
        ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
      let left := nativePositionSumWords seed (0 : NativePositionWords cut.2)
      let late := nativePositionSumWords (0 : NativePositionWords base.2) (U 1)
      let right := nativePositionPlaneWords_half common.2 late
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g 1 (k+1))
      let X := nativePositionPlanePrescribedTrack common D 0 left entry
      let Y h := nativePositionPlanePrescribedTrack common D 0 right
        (fun k => if k < h then entry (k+1) else entry k)
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let M (L : Σ I : Fin 2 → Type, NativePositionWordLabels I) (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass (m := q.val) ((nativePositionTrackLabels L k).2.degree q)
          κ ρ (R k) (R k) ((nativePositionTrackLabels L k).2.directions q)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ k, M base k 0 (U k 0) < ⊤ ∧ ENNReal.ofReal θ * M base k 0 (U k 0) ≤ 1/2) →
      M base 0 1 (U 0 1) < ⊤ →
      (∀ h k, M common k 0 (Y h k 0) < ⊤ ∧ ENNReal.ofReal θ * M common k 0 (Y h k 0) ≤ 1/2) →
      (∀ k m, M common k m (X k m) = M base k m (U k m)) ∧
      (∀ k, M common k 1 (X k 1) < ⊤) ∧
      ∀ h k, M common k 1 (Y h k 1) < ⊤ := by
  obtain ⟨θ₁, Γ₁, cap₁, hθ₁, hΓ₁, hcap₁, hNative⟩ :=
    selectedPositionPlaneTrack_markedMass_lt_top_of_restartActivity P
  obtain ⟨θ₂, Γ₂, cap₂, hθ₂, _, hcap₂, hMixed⟩ :=
    selectedPositionPlaneMixedPrefix_markedMass_lt_top_of_shifted P
  obtain ⟨cap₃, hcap₃, hAlign⟩ := selectedPositionPlaneTrack_half_eq_prescribed_of_inputMass P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  refine ⟨θ, Γ, min cap₁ (min cap₂ cap₃), hθ₁.trans_le (le_max_left ..),
    hΓ₁.trans (le_max_left ..), lt_min hcap₁ (lt_min hcap₂ hcap₃), ?_⟩
  intro κ ρ hκ hcap hρ hGram i g base seed D U cut common left late right entry X Y R M
    hz hDirs hOrd hSeed hOrdMixed
  have hWidth (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  have hSmall (c : ℝ) (hc : c ≤ θ) (E : ℝ≥0∞) (hE : ENNReal.ofReal θ * E ≤ 1/2) :
      ENNReal.ofReal c * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl).trans hE
  have hNativeMarked (k : ℕ) : M base k 1 (U k 1) < ⊤ := by
    simpa only [Nat.zero_add] using hNative κ hκ (hcap.trans (min_le_left ..)) ρ hρ (hWidth Γ₁ (le_max_left ..))
      i g 1 0 base seed hDirs k (fun j _ => by simpa only [Nat.zero_add] using hz j)
      (fun j _ => by
        simp only [Nat.zero_add]
        exact ⟨(hOrd j).1, hSmall θ₁ (le_max_left ..) _ (hOrd j).2⟩) hSeed
  have hLeft (k : ℕ) (m : Fin 2) : M common k m (X k m) = M base k m (U k m) := by
    have hX : X k = nativePositionPlaneTrack common D g 1 0 left k := by
      simpa only [Nat.zero_add] using nativePositionPlanePrescribedTrack_eq_native common D g 1 0 left k
    rw [hX]
    exact ((nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed k).1).familyMass_eq m κ ρ (R k) (R k)
  refine ⟨hLeft, fun k => (hLeft k 1).trans_lt (hNativeMarked k), ?_⟩
  let V := nativePositionPlaneTrack common D g 1 1 late
  let F k q := nativeJetPlaneFamilyMass (m := (q : Fin 2).val)
    ((nativePositionTrackLabels common k).2.degree q) κ ρ (R (k+1)) (R (k+1))
    ((nativePositionTrackLabels common k).2.directions q) (V k q)
  have hFinite (k : ℕ) (q : Fin 2) : F k q < ⊤ := by
    have hExt : NativePositionWordExtension (U (k+1)) (V k) := by
      have hRestart := nativePositionPlaneTrack_restart_one base D g 1 seed k
      have he := (nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed k).2
      let carrier := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
      let ext (p : carrier) := NativePositionWordExtension p.2 (V k)
      let native (j : ℕ) : carrier := ⟨nativePositionTrackLabels base j, U j⟩
      exact cast (congrArg ext (hRestart.trans (congrArg native (Nat.add_comm 1 k)))) he
    dsimp only [F]
    rw [hExt.familyMass_eq q κ ρ (R (k+1)) (R (k+1))]
    fin_cases q
    · exact (hOrd _).1
    · exact hNativeMarked _
  have hCommonDirs (m l p) : (common.2.directions m l p).length ≤ 2 := by
    cases l with
    | inl l => exact hDirs m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs 1 m l p
  have hWindow (k m l) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R (k+1) • x) ∂(V k m l).variation) < ⊤ :=
    nativePositionPlane_integral_lt_top_of_mass (nativePositionTrackLabels common k).2 κ ρ
      (R (k+1)) hρ (by dsimp [R]; positivity) m (V k)
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hFinite k m) l
  have hShift (k : ℕ) :
      M common k 1 (nativePositionPlanePrescribedTrack common D 0 right (fun j => entry (j+1)) k 1) < ⊤ := by
    have h := hAlign i g 1 common late k κ hκ.le
      (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
      (fun j _ => (hz j).trans (by norm_num)) hCommonDirs (fun j _ => hWindow j)
    change nativePositionPlaneWords_half (nativePositionTrackLabels common k).2 (V k) =
      nativePositionPlanePrescribedTrack common D 0 right (fun j => entry (j+1)) k at h
    rw [← h]
    change nativeJetPlaneFamilyMass _ κ ρ (R k) (R k) _
      (nativePositionPlaneWords_half (nativePositionTrackLabels common k).2 (V k) 1) < ⊤
    rw [nativePositionPlaneWords_half_familyMass _ _ _ _ _ _ hρ.le (by dsimp [R]; positivity)]
    rw [show R k / 2 = R (k+1) by simp only [R, pow_succ, mul_inv_rev]; ring]
    exact hFinite k 1
  intro h k
  exact hMixed κ ρ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hρ
    (hWidth Γ₂ (le_max_right ..)) i g 1 common right (fun j => entry (j+1)) h
    hz hCommonDirs (fun j _ => hShift j) (fun j _ =>
      ⟨(hOrdMixed h j).1, hSmall θ₂ (le_max_right ..) _ (hOrdMixed h j).2⟩) k

end TiltedIsing.Impl.Reference.Packet7R1
