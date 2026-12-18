-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedRawConnected
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedContactRead
import TiltedIsing.Impl.Reference.PlanePrescribedSubsetDifference
import Mathlib.Tactic

/-! # Signed connected contact differences at the window ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The canonical quartic and each ordinary degree-two contact have a
depth-independent signed difference bound over the connected cuts of a
tuple. The raw cut price cancels the inverse square of the shell radius. -/
theorem selectedPositionPlaneConnectedTuple_contactDifferenceAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {r : ℕ} {f : Fin (r+1) → ℕ}
        (β : ∀ k, Fin (f k) → Bool × Bool), 0 < r →
      ∀ (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) → (∀ k, 0 < f k) →
        ∀ (keep : Fin 0 ≃ Σ _ : Fin (r+1), Fin 0)
          (U V : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (factor : ℂ) (a A : ℝ), 0 < a → a + 4 * Real.sqrt Γ ≤ A →
        let mass (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
          ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
        (∀ k, mass k (U k) < ⊤) → (∀ k, mass k (V k) < ⊤) →
        ∀ lab : NativePositionLocalLabel 0,
          lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
        let read Y (K : NativePositionRetainedSubset f β) :=
          let ν := K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keep Y (fun _ => 1) factor
          nativePositionContactAmplitude (m := 0) (K.trim dirs (nativePositionSourceDegree_le 0))
            nativePositionTrimGeometryP K.colors 1 ν lab
        let price (k : Fin (r+1)) (μ : VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
          ENNReal.ofReal (A^(f k) * (Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)) / R^2) * mass k μ
        (∑' K : NativePositionRetainedSubset f β, ‖read U K - read V K‖ₑ) ≤
          14 * (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) *
            ‖factor‖ₑ * ENNReal.ofReal θ^r *
              ∑ t, ∏ k, if k = t then price k (U k - V k) else max (price k (U k)) (price k (V k)) := by
  classical
  obtain ⟨θ, Γ, κd, hθ, hΓ, hκd, hDiff⟩ :=
    selectedPositionPlaneConnectedTuple_untrimmedInputDifferenceAtRatio_le P
  obtain ⟨κf, hκf, hFinite⟩ := selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio P
  refine ⟨θ, Γ, min κd κf, hθ, hΓ, lt_min hκd hκf, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r f β hr root dirs hd hf keep U V factor a A ha hA mass hU hV lab hl read price
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin 0) := ⟨.inl ⟨0,hf k⟩⟩
  letI (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin 0) := hSlots k
  letI (k : Fin (r+1)) : IsFiniteMeasure (U k).variation :=
    ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt (hU k)⟩
  letI (k : Fin (r+1)) : IsFiniteMeasure (V k).variation :=
    ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt (hV k)⟩
  let ν (Y : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (K : NativePositionRetainedSubset f β) :=
    K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keep Y (fun _ => 1) factor
  let cutMass (K : NativePositionRetainedSubset f β)
      (μ : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
  let cutPrice (K : NativePositionRetainedSubset f β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
      cutMass K (ν U K - ν V K)
  let C := 24 * ENNReal.ofReal ((a^4 * R^2)⁻¹) + 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)
  have hCut (K : NativePositionRetainedSubset f β) : ‖read U K - read V K‖ₑ ≤ C * cutPrice K := by
    letI : Nonempty (Fin K.degree ⊕ Fin 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
    have hFin (Y : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hY : ∀ k, mass k (Y k) < ⊤) : cutMass K (ν Y K) < ⊤ :=
      hFinite i g j z hg hz κ hκ.le (hcap.trans (min_le_right ..)) K root dirs hd hSlots keep
        Y (fun _ => 1) factor hY
    have hFinMeasure (μ : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (hμ : cutMass K μ < ⊤) : IsFiniteMeasure μ.variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt hμ
    letI : IsFiniteMeasure (ν U K).variation := hFinMeasure _ (hFin U hU)
    letI : IsFiniteMeasure (ν V K).variation := hFinMeasure _ (hFin V hV)
    have hRead := nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
      (K.trim dirs (nativePositionSourceDegree_le 0)) R κ a hR hR₁ hκ ha K.degree_pos
      K.colors (ν U K) (ν V K) (hFin U hU) (hFin V hV)
    rcases hl with rfl | hl
    · exact hRead.1.trans (mul_le_mul' le_self_add le_rfl)
    · exact (hRead.2 lab hl).trans (mul_le_mul' le_add_self le_rfl)
  have hRaw := hDiff i g j z hg hz κ hκ.le (hcap.trans (min_le_left ..)) β hr root dirs hd hSlots
    keep U V (fun _ => 1) factor a A ha.le hA hU hV
  simp only [one_pow, one_smul, pow_zero, div_one, Nat.add_zero] at hRaw
  have hCancel (n : ℕ) : ENNReal.ofReal ((a^n * R^2)⁻¹) * ENNReal.ofReal (R^2) =
      ENNReal.ofReal ((a^n)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), mul_one]
  calc
    _ ≤ ∑' K, C * cutPrice K := ENNReal.tsum_le_tsum hCut
    _ = C * ∑' K, cutPrice K := ENNReal.tsum_mul_left
    _ ≤ C * _ := mul_le_mul' le_rfl hRaw
    _ = _ := by
      dsimp only [C]
      let Y := ∑ t, ∏ k, if k = t then price k (U k-V k) else max (price k (U k)) (price k (V k))
      calc
        _ = 14 * ((24 * ENNReal.ofReal ((a^4 * R^2)⁻¹) + 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹)) *
            ENNReal.ofReal (R^2)) * ‖factor‖ₑ * ENNReal.ofReal θ^r * Y := by ring
        _ = _ := by rw [add_mul, mul_assoc 24, mul_assoc 72, hCancel, hCancel]

end TiltedIsing.Impl.Reference.Packet7R1
