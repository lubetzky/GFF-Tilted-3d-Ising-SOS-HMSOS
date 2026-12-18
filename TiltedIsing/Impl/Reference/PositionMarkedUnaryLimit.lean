-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionMarkedContactLimit
public import TiltedIsing.Impl.Reference.NativeColumnUnaryRead
public import TiltedIsing.Impl.Reference.PositionUnaryContactSeries
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import Mathlib.Tactic

/-! # The signed marked unary contact sum on fixed plane inputs -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Proper unary contractions of fixed plane words have a signed contact
limit. The summable envelope uses the field-scaled marked input mass. -/
theorem selectedPositionMarkedUnaryContacts_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let d := (nativeDivisor D g j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (_hDirs : ∀ l k, (labels.directions 1 l k).length ≤ 2)
        (U : NativePositionWords labels) [∀ l, IsFiniteMeasure (U 1 l).variation]
        (a A : ℝ), 0 < a → 0 < A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 1 l).variation) < ⊤) →
      nativeJetPlaneFamilyMass (labels.degree 1) κ A R R (labels.directions 1)
        (fun l => d^(labels.degree 1 l/2) • U 1 l) < ⊤ →
      ∀ lab : NativePositionLocalLabel 1,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) :=
          ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) :=
          ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) Fact.out⟩
        ∑' l : I 1, ∑' K, nativePositionUnaryContactRowT labels D g j L.val lab U l K)
        (comap Subtype.val atTop)
        (𝓝 (∑' l : I 1, ∑' K : NativePositionProperUnarySubset (labels.colors 1 l),
          let dirs : Fin 1 → Fin (labels.degree 1 l) → List (Fin 2) := fun _ => labels.directions 1 l
          nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
            nativePositionTrimGeometryP K.val.colors 1
            (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs (fun k => ⟨0,k⟩)
              (fun _ => U 1 l) (fun _ => d) 1) lab)) := by
  classical
  obtain ⟨Γ, κb, hΓ, hκb, hBudget⟩ :=
    selectedPositionTorusMarkedUnaryContact_enorm_le_of_inputMass P
  obtain ⟨κl, hκl, hLimit⟩ := selectedPositionRetainedSubset_markedContact_tendsto P
  refine ⟨Γ, min κb κl, hΓ, lt_min hκb hκl, ?_⟩
  intro i g j D R d hz κ hκ hcap I labels hDirs U _ a A ha hA hReserve hGram hWin hMass lab
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let C := ENNReal.ofReal ((a^2)⁻¹ * (16*Γ/A^2))
  let scaled (l : I 1) := d^(labels.degree 1 l/2) • U 1 l
  let price (l : I 1) :=
    ENNReal.ofReal (A^(labels.degree 1 l) * (Real.sqrt R)^(labels.degree 1 l) *
      R^(ordinaryJetOrder (labels.directions 1 l) + 1) / R^2) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(scaled l).variation
  have hEnv : (∑' l, C * price l) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass).ne
  refine tendsto_tsum_of_enorm_le_envelope _ _ (fun l => C * price l) hEnv
    (Eventually.of_forall fun L l => ?_) (fun l => ?_)
  · let T := packet7InitialRadius D / 2 * L.val
    have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) L.property
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    have hle : nativeJetMass T κ A R R (labels.directions 1 l) (scaled l) ≤ price l := by
      unfold nativeJetMass price
      apply mul_le_mul' le_rfl
      have : Nonempty (Fin (labels.degree 1 l) ⊕ Fin (1 : Fin 2).val) :=
        ⟨.inl ⟨0, labels.positive _ l⟩⟩
      exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • y)
    have h := hBudget i g j hz L.property κ hκ (hcap.trans (min_le_left _ _))
      (labels.even 1 l) (labels.colors 1 l) (labels.directions 1 l) (hDirs l)
      (U 1 l) d a A ha hA hReserve hGram lab
    exact enorm_tsum_le_tsum_enorm.trans (h.trans (mul_le_mul' le_rfl hle))
  · simp only [tsum_fintype]
    refine tendsto_finsetSum _ (fun K _ => ?_)
    let dirs : Fin 1 → Fin (labels.degree 1 l) → List (Fin 2) := fun _ => labels.directions 1 l
    let keep : Fin 1 → Σ _ : Fin 1, Fin 1 := fun k => ⟨0,k⟩
    have hSlots : ∀ _ : Fin 1, Nonempty (Fin (labels.degree 1 l) ⊕ Fin 1) :=
      fun _ => ⟨.inl ⟨0, labels.positive _ l⟩⟩
    have h := hLimit i g j hz K.val 0 dirs (fun _ => hDirs l) keep hSlots (fun _ => U 1 l)
      (fun _ => d) 1 1 lab κ hκ.le (hcap.trans (min_le_right κb κl)) (fun _ => hWin l)
    have hne : (1 : Fin 2) ≠ 0 := by decide
    refine (h.congr (fun L => ?_)).trans_eq ?_
    · unfold nativePositionUnaryContactRowT
      simp only [ite_eq_right hne]
      rfl
    · rfl

end TiltedIsing.Impl.Reference.Packet7R1
