-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalCoupledVariation
import TiltedIsing.Impl.Reference.PlaneBirthInitialMass
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Terminal observation in the incoming path mass -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Observing the common terminal shell spends a fixed degree-width
reserve on the incoming field conversion. The resulting estimate is
in the same ordinary and marked masses used along the two paths. -/
theorem selectedPositionPlaneMarkedContactRow_readout_le_of_pathMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
    ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
    ∃ C > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {I : Fin 2 → Type} (L : NativePositionWordLabels I) (U V : NativePositionWords L),
      let M (q : Fin 2) (Y : NativePositionWords L) :=
        nativeJetPlaneFamilyMass (m := q.val) (L.degree q) κ ρ R R (L.directions q) (Y q)
      (∀ m l p, (L.directions m l p).length ≤ 2) →
      (∀ m, M m U < ⊤ ∧ M m V < ⊤) →
      ENNReal.ofReal θ * (M 0 U + M 0 V) ≤ 1/2 →
      ∀ l : NativePositionLocalLabel 1,
        let row Y := nativePositionPlaneMarkedContactRow L
          (nativePositionShellGeometryP D g j) (nativeDivisor D g j) Y l
        let out := nativeSourceUnitAtomAmplitude D g (j+1)
        (∑' τ, ‖row U τ / out - row V τ / out‖ₑ) ≤
          ENNReal.ofReal C * (M 1 (U-V) + M 1 V * M 0 (U-V)) := by
  obtain ⟨θ, Γ, cap, hθ, hΓ, hcap, hRead⟩ :=
    selectedPositionPlaneMarkedContactRow_normalized_difference_enorm_tsum_le P
  refine ⟨θ, Γ, cap, hθ, hΓ, hcap, ?_⟩
  intro κ ρ hκ hκcap hρ hGram
  let A := (24/25 : ℝ)*ρ
  let a := A/2
  let F := max 3 (32*θ)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hF : 0 < F := (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left ..)
  refine ⟨s.val*(a^2)⁻¹*F, mul_pos (mul_pos s.property (inv_pos.mpr (sq_pos_of_pos ha))) hF, ?_⟩
  intro i g j D R hz hz' I L U V M hDirs hFin hAct l row out
  have hR : 0 < R := by dsimp [R]; positivity
  have hΓsqrt : Real.sqrt Γ ≤ ρ/20 := by linarith
  have hΓA : Real.sqrt Γ ≤ A/4 := by dsimp [A]; linarith
  have hSquare : Γ ≤ (A/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hΓA 2
  have hTrees : a+4*Real.sqrt Γ ≤ A := by dsimp [a, A]; linarith
  have hReserve : a + A/4 ≤ A := by dsimp [a]; linarith
  have hWin (Y : NativePositionWords L) (hY : ∀ m, M m Y < ⊤) (m) (l) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Y m l).variation) < ⊤ :=
    nativePositionPlane_integral_lt_top_of_mass L κ ρ R hρ hR m Y
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hY m) l
  let d := (nativeDivisor D g j)⁻¹
  have hd : Real.sqrt ‖d‖ ≤ 25/24 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 25/24)]
    exact (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz).trans (by norm_num)
  have hWidth : A * Real.sqrt ‖d‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left hd hA.le).trans_eq (by dsimp [A]; ring)
  let N (m : Fin 2) (Y : NativePositionWords L) :=
    ∑' l, nativePositionPlaneLabelMass κ A R (L.directions m l) (Y m l)
  have hOrd (Y : NativePositionWords L) : N 0 Y ≤ M 0 Y := by
    have hAρ : A ≤ ρ := by dsimp [A]; linarith
    have h := nativePositionPlane_smul_familyMass_le L 0 κ A ρ R hA.le hR 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hAρ) Y
    simpa only [N, M, one_pow, one_smul, nativePositionPlaneLabelMass] using h
  have hOrdAct : ENNReal.ofReal θ *
      (∑' p : I 0, max (nativePositionPlaneLabelMass κ A R (L.directions 0 p) (U 0 p))
        (nativePositionPlaneLabelMass κ A R (L.directions 0 p) (V 0 p))) ≤ 1/2 := by
    refine (mul_le_mul' le_rfl ?_).trans hAct
    calc
      _ ≤ N 0 U + N 0 V := by
        dsimp only [N]
        rw [← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum fun _ => max_le (le_self_add) (le_add_self)
      _ ≤ _ := add_le_add (hOrd U) (hOrd V)
  have h := hRead i g j (hz.trans (by norm_num)) κ hκ.le hκcap L U V a A ha hA hReserve hSquare
    hTrees hDirs (hWin U fun m => (hFin m).1) (hWin V fun m => (hFin m).2) hOrdAct l out
  have hMark (Y : NativePositionWords L) :
      (∑' p, nativePositionPlaneLabelMass κ A R (L.directions 1 p) (d^(L.degree 1 p/2) • Y 1 p)) ≤
        M 1 Y := nativePositionPlane_smul_familyMass_le L 1 κ A ρ R hA.le hR d hWidth Y
  have hOut : ‖out⁻¹‖ₑ ≤ ENNReal.ofReal s.val := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hEq : out = nativeDivisor D g (j+1) * ((s.val/2 : ℝ) : ℂ)⁻¹ :=
      selectedNativeSourceUnitAtomAmplitude_eq P i g (j+1)
    rw [hEq, mul_inv_rev, inv_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos s.property).le]
    exact (mul_le_mul_of_nonneg_left (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) hz')
      (half_pos s.property).le).trans (by linarith [s.property])
  refine h.trans ?_
  have h₀ := hOrd (U-V)
  have h₁ := hMark (U-V)
  have h₂ := hMark V
  have hPrice : (3 : ℝ≥0∞) ≤ ENNReal.ofReal F := by
    rw [← ENNReal.ofReal_ofNat (n := 3)]
    exact ENNReal.ofReal_le_ofReal (le_max_left ..)
  have hPrice' : 32*ENNReal.ofReal θ ≤ ENNReal.ofReal F := by
    rw [← ENNReal.ofReal_ofNat (n := 32), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (le_max_right ..)
  calc
    _ ≤ ENNReal.ofReal s.val * ENNReal.ofReal ((a^2)⁻¹) *
        (ENNReal.ofReal F * M 1 (U-V) + ENNReal.ofReal F * (M 1 V * M 0 (U-V))) := by
      apply mul_le_mul' (mul_le_mul' hOut le_rfl)
      exact add_le_add (mul_le_mul' hPrice h₁)
        (by rw [← mul_assoc]; exact mul_le_mul' (mul_le_mul' hPrice' h₂) h₀)
    _ = _ := by
      rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul s.property.le,
        ← ENNReal.ofReal_mul (mul_nonneg s.property.le (inv_nonneg.mpr (sq_nonneg a)))]

end TiltedIsing.Impl.Reference.Packet7R1
