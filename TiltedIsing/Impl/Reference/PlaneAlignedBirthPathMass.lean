-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthPathMass
public import TiltedIsing.Impl.Reference.PlanePrescribedBirthDilation
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import Mathlib.Tactic

/-! # Source-path mass of a dyadically aligned birth column -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The full marked mass of the shifted column inherits the native
source-path estimate under halving. The late branch uses its actual
ordinary input and its own native ratios throughout. -/
theorem selectedPositionPlaneAlignedBirth_markedMass_le_sourcePath_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I) (χ : Bool) (t n : ℕ),
      let D := packet7C3SelectedChart P i
      ∀ (U : ∀ k, NativePositionWords (L k).2) (a : ℂ),
      let z := nativeStepRatio D g
      let K (k : ℕ) := L (k-1)
      let B := nativePositionPlaneBirthLabelsOn K χ (t+1)
      let Y := nativePositionPlaneBirthTrackOn K D χ (t+1) (fun k => U (k-1)) z a
      let A := nativePositionPlaneBirthLabelsOn L χ t
      let X := nativePositionPlaneBirthTrackOn L D χ t
        (fun k => nativePositionPlaneWords_half (L k).2 (U k)) (fun k => z (k+1)) a
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let mass (k : ℕ) (q : Fin 2) :=
        nativeJetPlaneFamilyMass ((B k).2.degree q) κ ρ (R (k+1)) (R (k+1)) ((B k).2.directions q) (Y k q)
      let aligned (k : ℕ) :=
        nativeJetPlaneFamilyMass ((A k).2.degree 1) κ ρ (R k) (R k) ((A k).2.directions 1) (X k 1)
      (∀ j ≤ t+n+1, ‖z j‖ ≤ 1/201) →
      (∀ k < n, ∀ q l p, ((B k).2.directions q l p).length ≤ 2) →
      (∀ k < n, mass k 0 < ⊤ ∧ ENNReal.ofReal θ * mass k 0 ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ *
          mass k 0 ≤ 1/100) →
      aligned n ≤ ENNReal.ofReal (decay (1/8))^n * mass 0 1 := by
  obtain ⟨θ, Γ, κp, hθ, hΓ, hκp, hPath⟩ :=
    selectedPositionPlaneBirthTrackOn_markedMass_le_sourcePath_of_activity P
  obtain ⟨κd, hκd, hDilate⟩ := selectedPositionPlaneBirthTrackOn_half_of_inputMass P
  refine ⟨θ, Γ, min κp κd, hθ, hΓ, lt_min hκp hκd, ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g L χ t n D U a z K B Y A X R mass aligned hz hDirs hAct
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hHalf (k : ℕ) : R k / 2 = R (k+1) := by
    simp only [R, ← Nat.add_assoc, pow_succ, mul_inv_rev]
    ring
  have hBound (k : ℕ) (hk : k ≤ n) : mass k 1 ≤ ENNReal.ofReal (decay (1/8))^k * mass 0 1 := by
    have h := hPath κ ρ hκ (hcap.trans (min_le_left ..)) hρ hGram hUnary
      i g K χ (t+1) k (fun j => U (j-1)) a
      (fun j hj => hz _ (by omega))
      (fun j hj => hDirs j (hj.trans_le hk))
      (fun j hj => by simpa only [mass, R, Nat.add_right_comm t 1 j, Nat.add_assoc] using hAct j (hj.trans_le hk))
    simpa only [mass, R, Nat.add_right_comm t 1 k, Nat.add_assoc, Nat.add_zero] using h
  have hStart : mass 0 1 < ⊤ := by
    let seedLabels := nativeSeedLabels (K (t+1)).2 χ
    let : Finite (nativeSeedIndex ((K (t+1)).1 0) 1) := (inferInstance : Finite PUnit.{1})
    exact nativePositionContactAtoms_plane_mass_lt_top seedLabels (fun _ _ => a) 1 κ ρ (R 1)
  have hFin (k : ℕ) (hk : k < n) (m : Fin 2) : mass k m < ⊤ := by
    fin_cases m
    · exact (hAct k hk).1
    · exact (hBound k hk.le).trans_lt (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hStart)
  have hWin (k : ℕ) (hk : k < n) (m : Fin 2) (l : (B k).1 m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R (k+1) • x) ∂(Y k m l).variation) < ⊤ := by
    apply nativePositionPlane_integral_lt_top_of_mass _ κ ρ (R (k+1)) hρ (hR _) m (Y k)
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact hFin k hk m
  have hD := hDilate i g z χ t n κ hκ.le (hcap.trans (min_le_right ..)) L U a
    (fun k hk => ⟨(hz _ (by omega)).trans (by norm_num), (hz _ (by omega)).trans (by norm_num),
      (hz _ (by omega)).trans (by norm_num)⟩) hDirs
    (fun k hk m l => by simpa only [R, ← Nat.add_assoc] using hWin k hk m l)
  let read (p : Σ B : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords B.2) :=
    nativeJetPlaneFamilyMass (p.1.2.degree 1) κ ρ (R n) (R n) (p.1.2.directions 1) (p.2 1)
  have hMass : read ⟨B n, nativePositionPlaneWords_half (B n).2 (Y n)⟩ = aligned n :=
    congrArg read hD
  rw [← hMass]
  dsimp only [read]
  rw [nativePositionPlaneWords_half_familyMass _ (Y n) 1 κ ρ (R n) hρ.le (hR _), hHalf]
  exact hBound n le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
