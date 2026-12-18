-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMixedBirthPrefixActivity
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
import TiltedIsing.Impl.Reference.PlaneAlignedBirthPathMass
import TiltedIsing.Impl.Reference.PlanePrescribedTrackDilation
import TiltedIsing.Impl.Reference.PlaneBirthInitialMass
import TiltedIsing.Impl.Reference.PlaneCommonBirthTelescope
import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import Mathlib.Tactic

/-! # The source-path budget for all aligned mixtures of a prepared history -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- All chronological cuts from a prepared later history have a common
marked source-path budget. The shifted prefix is obtained by dyadic
transport of the ordinary history and its signed marked column. -/
theorem selectedPositionPlaneAlignedMixedBirth_markedMass_le_of_ordinaryActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2) (w : ℤˣ) (χ : Bool) (t h : ℕ) (a : ℂ),
      let D := packet7C3SelectedChart P i
      let L := nativePositionTrackLabels base
      let U := nativePositionPlaneTrack base D g w 1 seed
      let entry (k : ℕ) := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let mixed (k : ℕ) := if k < h then entry (k+1) else entry k
      let V := nativePositionPlanePrescribedTrack base D 0 (nativePositionPlaneWords_half base.2 seed) mixed
      let Y := nativePositionPlaneBirthTrackOn L D χ t V (fun k => (mixed k).1) a
      let B := nativePositionPlaneBirthLabelsOn L χ t
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let mass (base' : Σ I : Fin 2 → Type, NativePositionWordLabels I) (k : ℕ) (m : Fin 2) :=
        nativeJetPlaneFamilyMass (m := m.val) (base'.2.degree m) κ ρ (R k) (R k) (base'.2.directions m)
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/201) →
      (∀ m l q, (base.2.directions m l q).length ≤ 2) →
      (∀ k m, mass (L k) (k+1) m (U k m) < ⊤) →
      (∀ k, let E := mass (L k) (k+1) 0 (U k 0)
        ENNReal.ofReal θ * E ≤ 1/2 ∧
          64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E ≤ 1/100) →
      (∀ k, let E := mass (L k) k 0 (V k 0)
        E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2 ∧
          64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E ≤ 1/100) →
      ∀ n, mass (B n) (t+n) 1 (Y n 1) ≤
        ENNReal.ofReal (decay (1/8))^n * (ENNReal.ofReal (ρ^2) * ‖a‖ₑ) := by
  obtain ⟨θ₁, Γ₁, cap₁, hθ₁, hΓ₁, hcap₁, hMixed⟩ :=
    selectedPositionPlaneMixedBirth_markedMass_le_of_prefixActivity P
  obtain ⟨θ₂, Γ₂, cap₂, hθ₂, hΓ₂, hcap₂, hAligned⟩ :=
    selectedPositionPlaneAlignedBirth_markedMass_le_sourcePath_of_activity P
  obtain ⟨cap₃, hcap₃, hDilate⟩ := selectedPositionPlaneTrack_half_eq_prescribed_of_inputMass P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  refine ⟨θ, Γ, min cap₁ (min cap₂ cap₃), hθ₁.trans_le (le_max_left ..),
    hΓ₁.trans (le_max_left ..), lt_min hcap₁ (lt_min hcap₂ hcap₃), ?_⟩
  intro κ ρ hκ hcap hρ hGram hUnary i g base seed w χ t h a D L U entry mixed V Y B R mass
    hz hDirs hFin hLate hEarly n
  have hGram' (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  have hUnary' (G : ℝ) (hG : G ≤ Γ) :
      ENNReal.ofReal (512*G/(24/25*ρ)^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hUnary
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (sq_nonneg _))
      (nativePositionPlaneTrimConstant_nonneg κ)
  have hAct (c : ℝ) (hc : c ≤ θ) (E : ℝ≥0∞)
      (hE : ENNReal.ofReal θ * E ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E ≤ 1/100) :
      ENNReal.ofReal c * E ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal c * E ≤ 1/100 :=
    ⟨(mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl).trans hE.1,
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hc)) le_rfl).trans hE.2⟩
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hDirLate (k : ℕ) :
      ∀ m l q, ((nativePositionPlaneBirthLabelsOn (fun j => L (j-1)) χ (t+1) k).2.directions m l q).length ≤ 2 := by
    induction k with
    | zero =>
      intro m l q
      exact nativeSeedLabels_directions_length_le _ _
        (nativePositionTrackLabels_directions_length_le_two base hDirs _ 0) m l q
    | succ k ih =>
      intro m
      refine Fin.cases ?_ (fun m => ?_) m
      · exact nativePositionTrackLabels_directions_length_le_two base hDirs (t+1+(k+1)-1) 0
      · obtain rfl : m = 0 := Fin.eq_zero m
        exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
          nativePositionLocalWordLabels_directions_length_le_two 1
  have hDirEarly (k : ℕ) : ∀ m l q, ((B k).2.directions m l q).length ≤ 2 := by
    induction k with
    | zero =>
      intro m l q
      exact nativeSeedLabels_directions_length_le _ _
        (nativePositionTrackLabels_directions_length_le_two base hDirs _ 0) m l q
    | succ k ih =>
      intro m
      refine Fin.cases ?_ (fun m => ?_) m
      · exact nativePositionTrackLabels_directions_length_le_two base hDirs (t+(k+1)) 0
      · obtain rfl : m = 0 := Fin.eq_zero m
        exact nativePositionShellWordLabels_directions_length_le_two _ _ ih
          nativePositionLocalWordLabels_directions_length_le_two 1
  have hOrd (k : ℕ) : nativePositionPlaneWords_half (L k).2 (U k) =
      nativePositionPlanePrescribedTrack base D 0 (nativePositionPlaneWords_half base.2 seed)
        (fun j => entry (j+1)) k := by
    apply hDilate i g w base seed k κ hκ.le (hcap.trans ((min_le_right ..).trans (min_le_right ..)))
      (fun j _ => (hz j).trans (by norm_num)) hDirs
    intro j _ m l
    apply nativePositionPlane_integral_lt_top_of_mass (L j).2 κ ρ (R (j+1)) hρ (hR _) m (U j)
    rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]
    exact hFin j m
  apply hMixed κ ρ hκ (hcap.trans (min_le_left ..)) hρ (hGram' Γ₁ (le_max_left ..))
    (hUnary' Γ₁ (le_max_left ..)) i g base (nativePositionPlaneWords_half base.2 seed) w χ t h a hz
    hDirEarly
  · intro k
    have hEq : mass (B k) (t+k) 0 (Y k 0) = mass (L (t+k)) (t+k) 0 (V (t+k) 0) := by
      cases k <;> rfl
    change mass (B k) (t+k) 0 (Y k 0) < ⊤ ∧
      ENNReal.ofReal θ₁ * mass (B k) (t+k) 0 (Y k 0) ≤ 1/2 ∧
        64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ₁ *
          mass (B k) (t+k) 0 (Y k 0) ≤ 1/100
    rw [hEq]
    exact ⟨(hEarly _).1, hAct θ₁ (le_max_left ..) _ (hEarly _).2⟩
  · intro _ k _
    let z := nativeStepRatio D g
    let X := nativePositionPlaneBirthTrackOn L D χ t
      (fun j => nativePositionPlaneWords_half (L j).2 (U j)) (fun j => z (j+1)) a
    let Z := nativePositionPlaneBirthTrackOn L D χ t
      (nativePositionPlanePrescribedTrack base D 0 (nativePositionPlaneWords_half base.2 seed)
        (fun j => entry (j+1))) (fun j => z (j+1)) a
    have hZ : X k = Z k := by
      apply nativePositionPlaneBirthTrackOn_congr_prefix
      · intro l _
        exact congrArg (fun U : NativePositionWords (L (t+l)).2 => U 0) (hOrd (t+l))
      · intros
        rfl
    have h := hAligned κ ρ hκ (hcap.trans ((min_le_right ..).trans (min_le_left ..))) hρ
      (hGram' Γ₂ (le_max_right ..)) (hUnary' Γ₂ (le_max_right ..)) i g L χ t k U a
      (fun j _ => hz j) (fun j _ => hDirLate j)
    have hBudget (j : ℕ) (_ : j < k) :
        let K (l : ℕ) := L (l-1)
        let A := (nativePositionPlaneBirthLabelsOn K χ (t+1) j).2
        let Y := nativePositionPlaneBirthTrackOn K D χ (t+1) (fun l => U (l-1)) z a
        let E := nativeJetPlaneFamilyMass (A.degree 0) κ ρ (R (t+(j+1))) (R (t+(j+1)))
          (A.directions 0) (Y j 0)
        E < ⊤ ∧ ENNReal.ofReal θ₂*E ≤ 1/2 ∧
          64*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ₂*E ≤ 1/100 := by
      have hj : t+1+j-1 = t+j := by omega
      have hr : t+(j+1) = (t+j)+1 := by omega
      let K (l : ℕ) := L (l-1)
      let A := (nativePositionPlaneBirthLabelsOn K χ (t+1) j).2
      let Z := nativePositionPlaneBirthTrackOn K D χ (t+1) (fun l => U (l-1)) z a
      have hEq : nativeJetPlaneFamilyMass (A.degree 0) κ ρ (R (t+(j+1))) (R (t+(j+1)))
          (A.directions 0) (Z j 0) = mass (L (t+j)) ((t+j)+1) 0 (U (t+j) 0) := by
        rw [hr]
        cases j with
        | zero => rfl
        | succ j =>
          change mass (L (t+1+(j+1)-1)) ((t+(j+1))+1) 0 (U (t+1+(j+1)-1) 0) = _
          rw [hj]
      dsimp only
      rw [hEq]
      exact ⟨hFin (t+j) 0, hAct θ₂ (le_max_right ..) _ (hLate (t+j))⟩
    have h' := h hBudget
    have hSeed := nativePositionPlaneBirthTrackOn_initialMarkedMass (fun j => L (j-1)) D χ (t+1)
      (fun j => U (j-1)) z a κ ρ (R (t+1)) (hR _)
    change mass (B k) (t+k) 1 (Z k 1) ≤ _
    rw [← hZ]
    exact h'.trans_eq (congrArg _ hSeed)

end TiltedIsing.Impl.Reference.Packet7R1
