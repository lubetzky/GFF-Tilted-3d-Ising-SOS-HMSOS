-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellGuardedLipschitz
import TiltedIsing.Impl.Reference.PositionShellUniformDifference
import Mathlib.Tactic

/-! # A fixed-depth ordinary shell bound at uniform working weights -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At fixed depth, a common small ordinary activity bound gives a
period- and coupling-independent Lipschitz coefficient for the full signed
ordinary output, including the extracted Taylor contacts. -/
theorem selectedPositionTorusOrdinaryShell_uniform_inputDifference
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D/2)*L
      ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g (j+1) ≠ 0 →
      ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 → ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (U V : NativePositionPeriodWords labels (T L) κ ρ R),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      let mass (Y : NativePositionPeriodWords labels (T L) κ ρ R) (m : Fin 2) :=
        nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R (labels.directions m) (Y m).val
      mass U 0 + mass V 0 ≤ ENNReal.ofReal (1/(2*θ)) →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows (Y : NativePositionPeriodWords labels (T L) κ ρ R) :=
        nativePositionShellRowsT_withContacts labels D g j L fun m => (Y m).val
      nativeJetFamilyMass (out.degree 0) (T L) κ ρ (R/2) (R/2) (out.directions 0)
        (rows U 0 - rows V 0) ≤
      C * nativeJetFamilyMass (labels.degree 0) (T L) κ ρ R R (labels.directions 0)
        ((U 0).val - (V 0).val) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ :=
    selectedPositionTorusShellDifference_le_uniform_of_activity_and_degreeReserves P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro j κ ρ hκ hCap hDegree
  let A := (24/25 : ℝ)*ρ
  let a := A/2
  have hρ : 0 < ρ :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (zero_lt_one.trans_le hΓ))).trans_le hDegree
  have hA : 0 < A := by dsimp [A]; positivity
  have hGram : Γ ≤ (A/4)^2 := by
    have h := Real.sqrt_nonneg Γ
    rw [← Real.sq_sqrt (zero_le_one.trans hΓ)]
    apply pow_le_pow_left₀ h
    dsimp [A]
    linarith
  obtain ⟨K, K', hK, hK', hBudget⟩ := hStep j κ ρ A ρ A a hκ hCap hρ hA hρ hA
    (half_pos hA) (by dsimp [a]; linarith) hGram (by dsimp [a, A]; linarith)
  let B := ENNReal.ofReal (1/(2*θ))
  refine ⟨K + K' * B, ENNReal.add_lt_top.mpr ⟨hK, ENNReal.mul_lt_top hK' ENNReal.ofReal_lt_top⟩, ?_⟩
  intro i g D R T hz hζ hd hInv L hL _ _ _ I labels U V hDirs mass hSmall out rows
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let ζ (m : Fin 2) := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
  let Au (m : Fin 2) := if m = 0 then ρ else A
  obtain ⟨_, hTree, hOrd, hMarked, hMarkedDegree⟩ :=
    nativePositionShell_degree_reserves_of_inverse_divisor_guard ρ Γ hΓ hDegree _ _ hd hInv
  have hGuards (m : Fin 2) :
      ζ m ≠ 0 ∧ ‖(ζ m)⁻¹ * d m‖ ≤ 2 ∧ ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + 4*Real.sqrt Γ ≤ A ∧
        A * Real.sqrt ‖d m‖ ≤ ρ ∧ Au m * Real.sqrt ‖d m‖ ≤ ρ ∧
        ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + Au m/4 ≤ Au m ∧ Γ ≤ (Au m/4)^2 := by
    have hRate : (17/16 : ℝ) ≤ 2 := by norm_num
    by_cases hm : m = 0
    · simpa only [d, ζ, Au, if_pos hm, mul_one, norm_one, Real.sqrt_one] using
        (show nativeDivisor D g (j+1) ≠ 0 ∧ ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2 ∧
          ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + 4*Real.sqrt Γ ≤ A ∧
          A ≤ ρ ∧ ρ ≤ ρ ∧ ρ * Real.sqrt (‖(nativeDivisor D g (j+1))⁻¹‖/2) + ρ/4 ≤ ρ ∧
          Γ ≤ (ρ/4)^2 from
          ⟨hζ, hInv.trans hRate, hTree, by dsimp [A]; linarith, le_rfl, hOrd⟩)
    · simp only [d, ζ, Au, if_neg hm, inv_one, one_mul, norm_one]
      have hRoot : Real.sqrt (1/2 : ℝ) ≤ 3/4 :=
        (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      have hTree' : ρ * Real.sqrt (1/2 : ℝ) + 4*Real.sqrt Γ ≤ A := by
        dsimp [A]
        linarith only [mul_le_mul_of_nonneg_left hRoot hρ.le, hDegree, hρ]
      exact ⟨one_ne_zero, hd.trans hRate, hTree', hMarkedDegree, hMarkedDegree, hMarked⟩
  let E (m : Fin 2) := ∑' l, max
    (nativeJetMass (T L) κ A R R (labels.directions m l) (d m^(labels.degree m l/2) • (U m).val l))
    (nativeJetMass (T L) κ A R R (labels.directions m l) (d m^(labels.degree m l/2) • (V m).val l))
  have hE (m : Fin 2) : E m ≤ mass U m + mass V m :=
    nativePosition_pairActivity_le_of_degreeReserve (labels.degree m) (labels.even m)
      (labels.directions m) (T L) κ R A ρ hA.le (d m) (hGuards m).2.2.2.1 (U m).val (V m).val
  have hFin (Y : NativePositionPeriodWords labels (T L) κ ρ R) (m : Fin 2) : mass Y m < ⊤ := by
    have h := (Y m).property
    change nativeJetFamilyMassAt _ _ _ _ _ _ _ _ < ⊤ at h
    simpa only [mass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T L)] using h
  have hEFin (m : Fin 2) : E m < ⊤ := (hE m).trans_lt (ENNReal.add_lt_top.mpr ⟨hFin U m, hFin V m⟩)
  have hEB : E 0 ≤ B := (hE 0).trans hSmall
  have hAct : ENNReal.ofReal θ * E 0 ≤ 1/2 := by
    calc
      _ ≤ ENNReal.ofReal θ * B := mul_le_mul' le_rfl hEB
      _ = ENNReal.ofReal (1/2 : ℝ) := by
        dsimp [B]
        rw [← ENNReal.ofReal_mul hθ.le]
        congr 1
        field_simp
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hOut := hBudget i g hz hGuards hL labels (fun m => (U m).val) (fun m => (V m).val)
    hDirs (nativePosition_spatialVariation_lt_top_of_finiteFamily labels _ κ ρ R hρ hR U)
    (nativePosition_spatialVariation_lt_top_of_finiteFamily labels _ κ ρ R hρ hR V) hEFin hAct 0
  refine hOut.trans ?_
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl hEB) le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
