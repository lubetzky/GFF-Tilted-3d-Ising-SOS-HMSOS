-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceiverPreparedPrice
public import TiltedIsing.Impl.RG.RouteBReferenceWardPairTransport

/-! # Absolute receiver rows from the selected prepared-state prices -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- The ordinary fitted price and the finite positive-order prepared prices
control the actual receiver words at the reserved spatial and degree prices.
The ordinary contact price is for the prescribed quartic on this chart. -/
theorem routeB_receiverAbsoluteRows_of_preparedActivity_and_ordinaryContact
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A C Q : ℝ)
      (c : Fin 3 → Bool → ℂ) (V : State),
      let D := packet7C3SelectedChart P i
      let k := Real.sqrt 2 * κ
      let E (j m : ℕ) (d a : ℝ) (U : SelectedPlaneWords) :=
        ∑' f, ∑' z : ReceiverLegs f × (Fin m → Fin 3),
          boundedSourceInputActivity 2 d a 1 j U ⟨f,m,z⟩
      0 < κ → κ ≤ κ₀ → 32 * Real.sqrt (384 / Real.pi^2) ≤ A → 0 ≤ C → 0 ≤ Q →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      B * (2 * ((128 * nativePositionPlaneTrimConstant k * C + Q) * ‖g‖)) < 1 →
      (∀ j, E j 0 k (8*(2*A)) (prepared D g j (V j)) ≤ ENNReal.ofReal (C*‖g‖)) →
      (∀ j m, 0 < m → m ≤ 2 → E j m k (8*(2*A)) (prepared D g j (V j)) < ⊤) →
      (∀ j, E j 0 κ (2*A) (receiverContact D g c j) ≤ ENNReal.ofReal (Q*‖g‖)) →
      absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (V j)) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := routeB_receiverAbsoluteRows_of_sliceActivity P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g κ A C Q c V D k E hκ hκcap hWide hC hQ hz hSmall hOrd hMarked hContact
  let M := 128 * nativePositionPlaneTrimConstant k
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (nativePositionPlaneTrimConstant_nonneg k)
  let F j m := ENNReal.ofReal M * E j m k (8*(2*A)) (prepared D g j (V j)) +
    E j m κ (2*A) (receiverContact D g c j)
  let price j m := if m = 0 then (M*C+Q)*‖g‖ else (F j m).toReal
  have hA : 0 ≤ A := le_trans (by positivity) hWide
  have hPrice j m : 0 ≤ price j m := by
    unfold price
    split
    · positivity
    · exact ENNReal.toReal_nonneg
  refine H i g κ A c V hκ.le hκcap hWide hz price hPrice ?_ ?_
  · intro j
    simpa only [price, ite_eq_left rfl, M] using hSmall
  · intro j f m hm
    have hSlice :
        (∑' z : ReceiverLegs f × (Fin m → Fin 3),
          boundedSourceInputActivity 2 κ (2*A) 1 j (receiverWords D g c j (V j)) ⟨f,m,z⟩) ≤ F j m := by
      by_cases h : Even f ∧ 0 < f
      · refine (routeB_receiverSliceActivity_le_of_prepared_and_contacts D g κ (2*A) c
          j f m V h.1 h.2 hm hκ (by positivity)).trans ?_
        unfold F E
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 128), ENNReal.ofReal_ofNat]
        have hDegree (d a : ℝ) (U : SelectedPlaneWords) :
            (∑' z : ReceiverLegs f × (Fin m → Fin 3),
              boundedSourceInputActivity 2 d a 1 j U ⟨f,m,z⟩) ≤ E j m d a U :=
          ENNReal.le_tsum (f := fun k : ℕ => ∑' z : ReceiverLegs k × (Fin m → Fin 3),
            boundedSourceInputActivity 2 d a 1 j U ⟨k,m,z⟩) f
        exact add_le_add (mul_le_mul' le_rfl (hDegree k (8*(2*A)) (prepared D g j (V j))))
          (hDegree κ (2*A) (receiverContact D g c j))
      · have hz (z : ReceiverLegs f × (Fin m → Fin 3)) :
            boundedSourceInputActivity 2 κ (2*A) 1 j (receiverWords D g c j (V j)) ⟨f,m,z⟩ = 0 := by
          unfold boundedSourceInputActivity
          exact ite_eq_right (fun h' => h ⟨h'.1,h'.2.1⟩)
        simp only [hz, tsum_zero, zero_le]
    refine hSlice.trans ?_
    by_cases hm0 : m = 0
    · subst m
      simp only [price, ite_eq_left rfl, F]
      refine (add_le_add (mul_le_mul' le_rfl (hOrd j)) (hContact j)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    · have hf : F j m ≠ ⊤ := (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hMarked j m (Nat.pos_of_ne_zero hm0) hm),
          routeB_receiverMarkedContact_activity_lt_top D g κ (2*A) c j m
            (Nat.pos_of_ne_zero hm0)⟩).ne
      simpa only [price, ite_eq_right hm0, ENNReal.ofReal_toReal hf] using
        (show F j m ≤ F j m from le_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
