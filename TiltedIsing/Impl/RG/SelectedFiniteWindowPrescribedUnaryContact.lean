-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedUnaryRatioDifference
import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactRead
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope
import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import Mathlib.Tactic

/-! # Untrimmed proper unary differences at the window ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Proper unary terms at the prescribed ratio cost the signed
incoming variation with a single-pair degree reserve. -/
theorem selectedPositionPlaneProperUnary_untrimmedInputDifferenceAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
        (a A : ℝ), 0 ≤ a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let Win (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      Win U < ⊤ → Win V < ⊤ →
      let ν (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 (fun _ => dirs)
          (fun l : Fin 0 => ⟨0,l⟩) (fun _ => μ) (fun _ => 1) 1
      (∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(ν U K - ν V K).variation) ≤
        5 * (Win (U - V) * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f)) := by
  obtain ⟨Γg, κg, hΓg, hκg, hGenerated⟩ := selectedPositionPlaneProperUnary_engineeringMass_of_inputMass P
  obtain ⟨Γd, κd, _, hκd, hDifference⟩ :=
    selectedPositionPlaneProperUnary_engineeringRatioDifference_of_inputMass P
  let Γ := max Γg Γd
  refine ⟨Γ, min κg κd, hΓg.trans (le_max_left ..), lt_min hκg hκd, ?_⟩
  intro i g j z D R hg hz κ hκ hcap f hf hpos β dirs hDirs U V _ _ a A ha hA hReserve hGram Win hU hV ν
  let z₀ := nativeStepRatio D g j
  let row z (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (K : NativePositionProperUnarySubset β) :=
    K.val.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 (fun _ => dirs)
      (fun l : Fin 0 => ⟨0,l⟩) (fun _ => μ) (fun _ => 1) 1
  let price (K : NativePositionProperUnarySubset β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree * R^(ordinaryJetOrder (K.val.directions (fun _ => dirs))))
  let mass (Y : ∀ K : NativePositionProperUnarySubset β,
      VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ∑' K, price K * ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(Y K).variation
  have hUV : Win (U - V) < ⊤ := by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hU, hV⟩
  have hLinear (K : NativePositionProperUnarySubset β) : ν U K - ν V K = row z (U-V) K := by
    have h := selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum P i g j z hg hz K.val 0
      (fun _ => dirs) (fun _ => hDirs) (fun _ => ⟨.inl ⟨0,hpos⟩⟩)
      (fun l : Fin 0 => ⟨0,l⟩) (fun _ => U) (fun _ => V) (fun _ => 1) 1 κ hκ (fun _ => hU) (fun _ => hV)
    dsimp only at h
    rw [Fin.sum_univ_one] at h
    have hWord : (fun x : Fin 1 => if x = 0 then U-V else if x < 0 then U else V) =
        fun _ => U-V := by
      funext x
      rw [Fin.eq_zero x]
      simp
    rw [hWord] at h
    exact h
  let C (G : ℝ) := Win (U - V) * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
    ENNReal.ofReal ((16*G/A^2)*A^f)
  have hCoeff (G : ℝ) (hG : G ≤ Γ) : C G ≤ C Γ := by
    dsimp only [C]
    apply mul_le_mul' le_rfl
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hBase : mass (row z₀ (U-V)) ≤ C Γ := by
    have h := (hGenerated i g j (hg.trans (by norm_num)) κ hκ (hcap.trans (min_le_left ..))
      hf hpos β dirs hDirs (U-V) 1 a A ha hA hReserve ((le_max_left ..).trans hGram) hUV).2
    simp only [one_pow, enorm_one, mul_one] at h
    exact h.trans (hCoeff Γg (le_max_left ..))
  have hChange : mass (row z (U-V) - row z₀ (U-V)) ≤ C Γ * 4 := by
    have h := hDifference i g j z z₀ hg hz hg κ hκ (hcap.trans (min_le_right ..))
      hf hpos β dirs hDirs (U-V) 1 a A ha hA hReserve ((le_max_right ..).trans hGram) hUV
    simp only [one_pow, enorm_one, mul_one] at h
    have hDist : ‖z-z₀‖ ≤ 1/2 := (norm_sub_le _ _).trans (by dsimp [z₀]; linarith)
    have hFour : ENNReal.ofReal (8*‖z-z₀‖) ≤ 4 := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact h.trans (mul_le_mul' (hCoeff Γd (le_max_right ..)) hFour)
  simp only [hLinear]
  change mass (row z (U-V)) ≤ 5 * C Γ
  calc
    _ ≤ mass (row z (U-V) - row z₀ (U-V)) + mass (row z₀ (U-V)) := by
      simp only [mass, ← ENNReal.tsum_add]
      apply ENNReal.tsum_le_tsum
      intro K
      rw [← mul_add, ← lintegral_add_measure]
      apply mul_le_mul' le_rfl
      apply lintegral_mono' _ le_rfl
      rw [show row z (U-V) K = (row z (U-V) K - row z₀ (U-V) K) + row z₀ (U-V) K by abel]
      exact VectorMeasure.variation_add_le
    _ ≤ C Γ * 4 + C Γ := add_le_add hChange hBase
    _ = _ := by ring

/-- The positive-contraction terms of the unary signed contact spend
their raw engineering price at the prescribed ratio. The resulting
quartic and degree-two differences have no shell-radius loss. -/
theorem selectedPositionPlaneProperUnary_contactDifferenceAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {f : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
        (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let Win (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      Win U < ⊤ → Win V < ⊤ →
      ∀ lab : NativePositionLocalLabel 0,
        lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
      let read (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (K : NativePositionProperUnarySubset β) :=
        let ν := K.val.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 (fun _ => dirs)
          (fun l : Fin 0 => ⟨0,l⟩) (fun _ => μ) (fun _ => 1) 1
        nativePositionContactAmplitude (m := 0)
          (K.val.trim (fun _ => dirs) (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.val.colors 1 ν lab
      let price := ENNReal.ofReal (A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2) * Win (U-V)
      (∑' K : NativePositionProperUnarySubset β, ‖read U K - read V K‖ₑ) ≤
        5 * (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) *
          ENNReal.ofReal (16*Γ/A^2) * price := by
  obtain ⟨Γ, κd, hΓ, hκd, hDiff⟩ := selectedPositionPlaneProperUnary_untrimmedInputDifferenceAtRatio_le P
  obtain ⟨κf, hκf, hFinite⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨Γ, min κd κf, hΓ, lt_min hκd hκf, ?_⟩
  intro i g j z D R hg hz κ hκ hcap f hf hpos β dirs hd U V _ _ a A ha hA hRes hGram Win hU hV lab hl read price
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let ν (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (K : NativePositionProperUnarySubset β) :=
    K.val.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 (fun _ => dirs)
      (fun l : Fin 0 => ⟨0,l⟩) (fun _ => μ) (fun _ => 1) 1
  let cutMass (K : NativePositionProperUnarySubset β)
      (μ : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
  let cutPrice (K : NativePositionProperUnarySubset β) :=
    ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
      R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) * cutMass K (ν U K - ν V K)
  let C := 24 * ENNReal.ofReal ((a^4 * R^2)⁻¹) + 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)
  have hCut (K : NativePositionProperUnarySubset β) : ‖read U K - read V K‖ₑ ≤ C * cutPrice K := by
    let : Nonempty (Fin K.val.degree ⊕ Fin 0) := ⟨.inl ⟨0,K.val.degree_pos⟩⟩
    have hFin (Y : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hY : Win Y < ⊤) : cutMass K (ν Y K) < ⊤ := by
      have h := hFinite i g j z hg hz κ hκ.le (hcap.trans (min_le_right ..))
        (r := 0) (m := 0) (f := fun _ => f) (src := fun _ => 0) (β := fun _ => β)
        K.val 0 (fun _ => dirs) (fun _ => hd) (fun _ => ⟨.inl ⟨0,hpos⟩⟩)
        (fun l => ⟨0,l⟩) (fun _ => Y) (fun _ => 1) 1 (fun _ => hY)
      exact h
    have hFinMeasure (μ : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hμ : cutMass K μ < ⊤) : IsFiniteMeasure μ.variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt hμ
    let : IsFiniteMeasure (ν U K).variation := hFinMeasure _ (hFin U hU)
    let : IsFiniteMeasure (ν V K).variation := hFinMeasure _ (hFin V hV)
    have hRead := nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
      (K.val.trim (fun _ => dirs) (nativePositionSourceDegree_le 0)) R κ a hR hR₁ hκ ha K.val.degree_pos
      K.val.colors (ν U K) (ν V K) (hFin U hU) (hFin V hV)
    rcases hl with rfl | hl
    · exact hRead.1.trans (mul_le_mul' le_self_add le_rfl)
    · exact (hRead.2 lab hl).trans (mul_le_mul' le_add_self le_rfl)
  have hRaw := hDiff i g j z hg hz κ hκ.le (hcap.trans (min_le_left ..)) hf hpos β dirs hd
    U V a A ha.le hA hRes hGram hU hV
  have hUnits : Win (U-V) * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
      ENNReal.ofReal ((16*Γ/A^2)*A^f) =
      ENNReal.ofReal (R^2) * ENNReal.ofReal (16*Γ/A^2) * price := by
    have hΓ₀ : 0 ≤ Γ := zero_le_one.trans hΓ
    dsimp only [price]
    rw [ENNReal.ofReal_mul (p := 16*Γ/A^2) (by positivity),
      show A^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2 =
          ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) * (A^f * (R^2)⁻¹) by ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ (Real.sqrt R)^f * R^(ordinaryJetOrder dirs)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ A^f)]
    have hCancel : ENNReal.ofReal (R^2) * ENNReal.ofReal ((R^2)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), ENNReal.ofReal_one]
    calc
      _ = _ * (ENNReal.ofReal (R^2) * ENNReal.ofReal ((R^2)⁻¹)) := by rw [hCancel, mul_one]
      _ = _ := by ring
  have hCancel (n : ℕ) : ENNReal.ofReal ((a^n * R^2)⁻¹) * ENNReal.ofReal (R^2) =
      ENNReal.ofReal ((a^n)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), mul_one]
  calc
    _ ≤ ∑' K, C * cutPrice K := ENNReal.tsum_le_tsum hCut
    _ = C * (∑' K, cutPrice K) := ENNReal.tsum_mul_left
    _ ≤ C * _ := mul_le_mul' le_rfl hRaw
    _ = _ := by
      rw [hUnits]
      calc
        _ = 5 * (C * ENNReal.ofReal (R^2)) * ENNReal.ofReal (16*Γ/A^2) * price := by ring
        _ = _ := by dsimp only [C]; rw [add_mul, mul_assoc 24, mul_assoc 72, hCancel, hCancel]

end TiltedIsing.Impl.Reference.Packet7R1
