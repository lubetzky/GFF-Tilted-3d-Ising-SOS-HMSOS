-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrdinaryEntryInjection
import TiltedIsing.Impl.Reference.PlanePrescribedRawMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import Mathlib.Tactic

/-! # Ordinary injection for adjacent chronological cuts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On adjacent cuts the changed shell uses the same incoming words.
The larger-width budget for the lower cut pays for its undivided output. -/
theorem selectedPositionPlaneChronological_ordinaryInjection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d C θ Γ cap : ℝ, 0 < d ∧ 0 < C ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ ρ B : ℝ, 0 < κ → κ ≤ cap → 0 < ρ →
      20 * Real.sqrt Γ ≤ ρ → 0 ≤ B → ∃ K > 0,
      ∀ i w (g : ℂ) (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : NativePositionWords base.2) (h : ℕ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let Y cut := nativePositionPlanePrescribedTrack base D 0 seed
        (fun k => if k < cut then entry (k+1) else entry k)
      let L := nativePositionTrackLabels base
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let mass (k : ℕ) (q : Fin 2) (width : ℝ) :=
        nativeJetPlaneFamilyMass (m := q.val) ((L k).2.degree q) κ width (R k) (R k)
          ((L k).2.directions q)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ q l p, ((L h).2.directions q l p).length ≤ 2) →
      (∀ q, mass h q ρ (Y h h q) < ⊤) →
      mass h 0 ρ (Y h h 0) ≤ ENNReal.ofReal B →
      mass (h+1) 0 ρ (Y h (h+1) 0) ≤ ENNReal.ofReal B →
      ENNReal.ofReal θ * mass h 0 ρ (Y h h 0) ≤ 1/2 →
      mass (h+1) 0 ((24/25 : ℝ)^2*ρ) (Y (h+1) (h+1) 0 - Y h (h+1) 0) ≤
        ENNReal.ofReal (K*‖g‖*decay (1/2)^h) := by
  obtain ⟨S, hS, hInjection⟩ :=
    selectedPositionPlaneOrdinaryEntry_injection_le_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, C, θ, Γ, cap, hd, hC, hθ, hΓ, hcap, hEntry⟩ := hInjection P hs
  refine ⟨d, C, θ, Γ, cap, hd, hC, hθ, hΓ, hcap, ?_⟩
  intro κ ρ B hκ hκcap hρ hGram hB
  let A := (24/25 : ℝ)*ρ
  let a := (24/25 : ℝ)*A
  let T := nativePositionPlaneTrimConstant κ
  let J := (512*Γ/A^2*T)*B + 832*T*θ*B^2 + B + a^4
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨C*(J+1), by positivity, ?_⟩
  intro i w g base seed h hg D entry Y L R mass hz hDirs hFin hMass hOut hActivity
  have hR : 0 < R h := by dsimp [R]; positivity
  have hRadius : R (h+1) = R h/2 := by simp only [R, pow_succ, mul_inv_rev]; ring
  have hDiv := nativeDivisor_inv_norm_le_of_smallStepRatio D g (h+2) (hz (h+2))
  have hSqrt : Real.sqrt (‖(nativeDivisor D g (h+2))⁻¹‖/2) ≤ 18/25 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 18/25)]
    linarith
  have hS := mul_le_mul_of_nonneg_left hSqrt ha.le
  have hΓs : Real.sqrt Γ ≤ ρ/20 := by linarith
  have hWidth : a * Real.sqrt (‖(nativeDivisor D g (h+2))⁻¹‖/2) + A/4 ≤ A := by
    dsimp [a] at hS ⊢
    linarith
  have hTrees : a * Real.sqrt (‖(nativeDivisor D g (h+2))⁻¹‖/2) + 4*Real.sqrt Γ ≤ A := by
    dsimp [a, A] at hS ⊢
    linarith
  have hGram' : Γ ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt hΓ₀]
    apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ 2
    dsimp [A]
    linarith
  have hSmall : mass h 0 A (Y h h 0) ≤ mass h 0 ρ (Y h h 0) := by
    have hAρ : A ≤ ρ := by dsimp [A]; linarith
    have he := nativePositionPlane_smul_familyMass_le (L h).2 0 κ A ρ (R h) hA.le hR 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hAρ) (Y h h)
    simpa only [mass, nativeJetPlaneFamilyMass, one_pow, one_smul] using he
  have hWin (q) (l) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R h • x) ∂(Y h h q l).variation) < ⊤ :=
    nativePositionPlane_integral_lt_top_of_mass (L h).2 κ ρ (R h) hρ hR q (Y h h)
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hFin q) l
  have hChanged := hEntry i w h g hg hz κ A hκ hκcap hA
    hWidth hGram' hTrees (L h).2 (Y h h) hDirs hWin
    ((mul_le_mul' le_rfl hSmall).trans hActivity)
  have hPair := nativePositionPlanePrescribedTrack_chronological_succ base D 0 h seed
    entry (fun k => entry (k+1))
  simp only [Nat.zero_add] at hPair
  have hDivOut : ‖nativeDivisor D g (h+1)‖ ≤ 1+1/201 := by
    rw [nativeDivisor_eq_one_add_stepRatio]
    exact (norm_add_le _ _).trans (by simpa only [norm_one] using add_le_add_right (hz (h+1)) 1)
  have hDivSqrt : Real.sqrt ‖nativeDivisor D g (h+1)‖ ≤ 25/24 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 25/24)]
    exact hDivOut.trans (by norm_num)
  have hRawReserve : A * Real.sqrt ‖nativeDivisor D g (h+1)‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hDivSqrt hA.le).trans_eq (by dsimp [A]; ring)
  have hRaw := nativePositionPlanePrescribedTrack_ordinaryRawMass_le base D seed
    (fun k => if k < h then entry (k+1) else entry k) h κ A ρ hA.le
    (by simpa only [lt_irrefl, ite_false, entry] using
      nativeDivisor_ne_zero_of_stepRatio_le D g (h+1) ((hz (h+1)).trans (by norm_num)))
    (by simpa only [lt_irrefl, ite_false, entry] using hRawReserve)
  dsimp only at hChanged hRaw
  simp only [lt_irrefl, ite_false, entry] at hRaw
  have hOut' := hRaw.trans hOut
  rw [show ((2 : ℝ)^(h+1))⁻¹ = R h/2 from hRadius] at hOut'
  have hAq : a = (24/25 : ℝ)^2*ρ := by dsimp [a, A]; ring
  rw [← hAq]
  change nativeJetPlaneFamilyMass ((L (h+1)).2.degree 0) κ a (R (h+1)) (R (h+1))
    ((L (h+1)).2.directions 0) (Y (h+1) (h+1) 0 - Y h (h+1) 0) ≤ _
  let rows k := nativePositionShellCoefficients (L h).2 nativePositionLocalWordLabels
    (nativePositionShellGeometryPAtRatio D h (nativeStepRatio D g k)) nativePositionTrimGeometryP
    (1 + nativeStepRatio D g k) (nativeDivisor D g (k+1)) (Y h h)
    (nativePositionContactAtoms nativePositionLocalWordLabels (nativePositionPrescribedContacts D g w (k+1)))
  have hFirst : Y (h+1) (h+1) = rows (h+1) := hPair.1
  have hSecond : Y h (h+1) = rows h := hPair.2
  let E := mass h 0 A (Y h h 0)
  let raw := nativePositionShellCoefficients (L h).2 nativePositionLocalWordLabels
    (nativePositionShellGeometryP D g h) nativePositionTrimGeometryP
    (nativeDivisor D g h) 1 (Y h h) 0
  let read width := nativeJetPlaneFamilyMass (m := 0) ((L (h+1)).2.degree 0) κ width (R h/2) (R h/2)
    ((L (h+1)).2.directions 0)
  let J' := ENNReal.ofReal (512*Γ/A^2*T)*E +
    832*ENNReal.ofReal T*ENNReal.ofReal θ*E^2 + read A (raw 0) + ENNReal.ofReal (a^4)
  have hRaw' : read A (raw 0) ≤ ENNReal.ofReal B := by
    dsimp only [read, raw]
    rw [nativeDivisor_eq_one_add_stepRatio]
    exact hOut'
  have hChanged' : read a (rows (h+1) 0 - rows h 0) ≤
      ENNReal.ofReal (C*‖g‖*decay (1/2)^h) * J' := by
    dsimp only [read, rows]
    rw [← nativeDivisor_eq_one_add_stepRatio D g (h+1), ← nativeDivisor_eq_one_add_stepRatio D g h]
    exact hChanged
  have hArg : Y (h+1) (h+1) 0 - Y h (h+1) 0 = rows (h+1) 0 - rows h 0 :=
    congrArg₂ (fun X Z : NativePositionWords (L (h+1)).2 => X 0 - Z 0) hFirst hSecond
  rw [hRadius]
  change read a (Y (h+1) (h+1) 0 - Y h (h+1) 0) ≤ _
  refine (congrArg (read a) hArg).le.trans ?_
  let JBound := ENNReal.ofReal (512*Γ/A^2*T) * ENNReal.ofReal B +
    832*ENNReal.ofReal T*ENNReal.ofReal θ*(ENNReal.ofReal B)^2 + ENNReal.ofReal B + ENNReal.ofReal (a^4)
  have hBound : J' ≤ JBound := by
    have hE : E ≤ ENNReal.ofReal B := hSmall.trans hMass
    exact add_le_add
      (add_le_add (add_le_add (mul_le_mul' (a := ENNReal.ofReal (512*Γ/A^2*T)) le_rfl hE)
        (mul_le_mul' (a := 832 * ENNReal.ofReal T * ENNReal.ofReal θ) le_rfl
          (pow_le_pow_left' hE 2)))
        hRaw') (le_refl (ENNReal.ofReal (a^4)))
  have hJ' : JBound = ENNReal.ofReal J := by
    dsimp only [JBound, J]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 512*Γ/A^2*T),
      ← ENNReal.ofReal_pow hB, ← ENNReal.ofReal_ofNat (n := 832),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 832),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 832*T),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 832*T*θ),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) hB,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (hChanged'.trans (mul_le_mul' le_rfl hBound)).trans ?_
  rw [hJ', ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le (norm_nonneg g)) (pow_nonneg (decay_pos _).le _))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C*J*‖g‖*decay (1/2)^h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : J ≤ J+1) hC.le) (norm_nonneg g))
        (pow_nonneg (decay_pos _).le _)

end TiltedIsing.Impl.Reference.Packet7R1
