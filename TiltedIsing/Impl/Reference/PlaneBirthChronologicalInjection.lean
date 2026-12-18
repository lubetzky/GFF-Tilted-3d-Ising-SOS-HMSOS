-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedEntryInjection
public import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
import Mathlib.Tactic

/-! # The changed shell on the centered source column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a chronological replacement after the birth, both histories use
the same signed incoming source column. The changed entry gains the
half-rate times the incoming marked mass. The amplitude is held fixed,
so this also applies to the entry part of a replacement at the birth. -/
theorem selectedPositionPlaneBirthChronological_markedInjection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C θ Γ cap : ℝ, 0 < d ∧ 0 < C ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ A : ℝ, 0 < κ → κ ≤ cap → 0 < A →
        let ρ := (24/25 : ℝ)^2*A
        16*Real.sqrt Γ ≤ ρ →
        ∀ i w χ (g : ℂ) (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
          (seed : NativePositionWords base.2) (t n : ℕ) (a : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let j := t+n
        let e cut k := if k < cut then k+1 else k
        let L := nativePositionTrackLabels base
        let U cut := nativePositionPlanePrescribedTrack base D 0 seed
          (fun k => (nativeStepRatio D g (e cut k), nativeDivisor D g (e cut k+1),
            nativePositionPrescribedContacts D g w (e cut k+1)))
        let z cut k := nativeStepRatio D g (e cut k)
        let Y cut := nativePositionPlaneBirthTrackOn L D χ t (U cut) (z cut) a
        let B := nativePositionPlaneBirthLabelsOn L χ t
        let R (k : ℕ) : ℝ := ((2 : ℝ)^(t+k))⁻¹
        let M (k : ℕ) (q : Fin 2) (width : ℝ) :=
          nativeJetPlaneFamilyMass (m := q.val) ((B k).2.degree q) κ width (R k) (R k) ((B k).2.directions q)
        (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
        (∀ m l k, ((B n).2.directions m l k).length ≤ 2) →
        (∀ m, M n m A (Y j n m) < ⊤) →
        ENNReal.ofReal θ * M n 0 A (Y j n 0) ≤ 1/2 →
        let T := ENNReal.ofReal (nativePositionPlaneTrimConstant κ)
        let X width := ENNReal.ofReal (512*Γ/width^2*nativePositionPlaneTrimConstant κ)
        M (n+1) 1 ρ (Y (j+1) (n+1) 1 - Y j (n+1) 1) ≤
          (8*X (24/25*A) + 832*T + 51*((3/5 : ℝ≥0∞)+X (24/25*ρ)+96*T)) *
            (ENNReal.ofReal (C*‖g‖*decay (1/2)^j) * M n 1 A (Y j n 1)) := by
  obtain ⟨S, hS, hRun⟩ := selectedPositionPlaneMarkedEntry_injection_le_of_proposition10
    support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, C, θ, Γ, cap, hd, hC, hθ, hΓ, hCap, hInjection⟩ := hRun P hs
  refine ⟨d, C, θ, Γ, cap, hd, hC, hθ, hΓ, hCap, ?_⟩
  intro κ A hκ hκcap hA ρ hGram i w χ g base seed t n a hg D j e L U z Y B R M hz hDirs hFin
    hAct T X
  have hIndex (k : ℕ) (hk : k < j) : e (j+1) k = e j k := by
    simp only [e, if_pos hk, if_pos (hk.trans (Nat.lt_succ_self j))]
  have hCommon : Y (j+1) n = Y j n := by
    apply nativePositionPlaneBirthTrackOn_congr_prefix
    · intro k hk
      apply congrArg (fun V : NativePositionWords (L (t+k)).2 => V 0)
      apply nativePositionPlanePrescribedTrack_congr_prefix
      intro q hq
      have hqj : q < j := by dsimp [j]; omega
      rw [hIndex q hqj]
    · intro k hk
      exact congrArg (nativeStepRatio D g) (hIndex (t+k) (Nat.add_lt_add_left hk t))
  have hR : 0 < R n := by dsimp [R]; positivity
  have hWin (m) (l) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R n • x) ∂(Y j n m l).variation) < ⊤ :=
    nativePositionPlane_integral_lt_top_of_mass (B n).2 κ A (R n) hA hR m (Y j n)
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hFin m) l
  have h := hInjection i j g hg (hz j) (hz (j+1)) κ A hκ hκcap hA hGram
    (B n).2 nativePositionLocalWordLabels (Y j n) (fun _ _ => 0) hDirs hWin hAct
  have hRadius : R (n+1) = R n/2 := by
    simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
    ring
  dsimp only [M]
  rw [hRadius]
  have hNew : z (j+1) (t+n) = nativeStepRatio D g (j+1) := by
    change nativeStepRatio D g (if j < j+1 then j+1 else j) = _
    rw [if_pos (Nat.lt_succ_self j)]
  have hOld : z j (t+n) = nativeStepRatio D g j := by
    change nativeStepRatio D g (if j < j then j+1 else j) = _
    rw [if_neg (lt_irrefl j)]
  have hNewRow : Y (j+1) (n+1) 1 =
      nativePositionShellCoefficients (B n).2 nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g (j+1))) nativePositionTrimGeometryP
        (nativeDivisor D g (j+1)) (nativeDivisor D g (j+1)) (Y j n)
        (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) 1 := by
    change nativePositionPlaneBirthTrackOn L D χ t (U (j+1)) (z (j+1)) a (n+1) 1 = _
    rw [nativePositionPlaneBirthTrackOn, hNew, show
      nativePositionPlaneBirthTrackOn L D χ t (U (j+1)) (z (j+1)) a n = Y j n from hCommon]
    rfl
  have hOldRow : Y j (n+1) 1 =
      nativePositionShellCoefficients (B n).2 nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) nativePositionTrimGeometryP
        (nativeDivisor D g j) (nativeDivisor D g (j+1)) (Y j n)
        (nativePositionContactAtoms nativePositionLocalWordLabels (fun _ _ => 0)) 1 := by
    change nativePositionPlaneBirthTrackOn L D χ t (U j) (z j) a (n+1) 1 = _
    rw [nativePositionPlaneBirthTrackOn, hOld]
    rfl
  rw [hNewRow, hOldRow]
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
