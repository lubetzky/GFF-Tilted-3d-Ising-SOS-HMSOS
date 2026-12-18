-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarState
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Absolute occurrence rows and the two-source scalar on one receiver -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- The ordinary price and the two marked prices control the absolute rows of
the actual localized receiver at the common spatial exponent. -/
theorem routeB_receiverAbsoluteRows_of_sliceActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A : ℝ)
      (c : Fin 3 → Bool → ℂ) (V : State),
      let D := packet7C3SelectedChart P i
      let R j := receiverWords D g c j (V j)
      0 ≤ κ → κ ≤ κ₀ → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      ∀ (price : ℕ → ℕ → ℝ), (∀ j m, 0 ≤ price j m) →
        (∀ j, B * (2 * price j 0) < 1) →
        (∀ j f m, m ≤ 2 →
          (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity 2 κ (2*A) 1 j (R j) ⟨f,m,z⟩) ≤
              ENNReal.ofReal (price j m)) →
        absoluteRowsTaylorLocalized D g κ R := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := absoluteRowsTaylorLocalized_of_geometric P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g κ A c V D R hκ hκcap hWide hz price hPrice hSmall hSlice
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hWide
  refine H i g κ R hκ hκcap hz ?_ ?_
  · intro j f m he hf hm β col
    have hWord : boundedSourceInputActivity 2 κ (2*A) 1 j (R j) ⟨f,m,β,col⟩ < ⊤ :=
      ((ENNReal.le_tsum (f := fun z =>
        boundedSourceInputActivity 2 κ (2*A) 1 j (R j) ⟨f,m,z⟩) (β,col)).trans
          (hSlice j f m hm)).trans_lt ENNReal.ofReal_lt_top
    let r : ℝ := ((2 : ℝ)^j)⁻¹
    have hr : 0 < r := by dsimp [r]; positivity
    let w := (2*A * Real.sqrt r)^f *
      r^((∑ k, (selectedPlaneDirections (β k)).length) + m) / r^2 * (1 : ℝ)^m / m.factorial
    have hw : 0 < w := by unfold w; positivity
    rw [boundedSourceInputActivity, ite_eq_left ⟨he,hf,hm⟩] at hWord
    change ENNReal.ofReal w * _ < ⊤ at hWord
    exact ⟨complexMeasure_isFiniteMeasure_variation _,
      ENNReal.lt_top_of_mul_ne_top_right hWord.ne (ENNReal.ofReal_pos.mpr hw).ne'⟩
  · intro j n m h out col
    exact boundedSourceGeometric_of_sliceActivity 2 B κ A j (R j) hB.le hA hWide
      (price j) (hPrice j) (hSmall j) (hSlice j) out col h.2.1

/-- The scalar occurrence series can be installed in every shell while retaining
the incoming receiver words. The absolute bound transfers to that state. -/
theorem routeB_receiverScalarState_of_sliceActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g κ A : ℝ)
      (c : Fin 3 → Bool → ℂ) (V : State),
      let D := packet7C3SelectedChart P i
      let R j := receiverWords D g c j (V j)
      0 ≤ κ → κ ≤ κ₀ → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      ∀ (price : ℕ → ℕ → ℝ), (∀ j m, 0 ≤ price j m) →
        (∀ j, B * (2 * price j 0) < 1) →
        (∀ j f m, m ≤ 2 →
          (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
            boundedSourceInputActivity 2 κ (2*A) 1 j (R j) ⟨f,m,z⟩) ≤
              ENNReal.ofReal (price j m)) →
        ∃ S : State, (∀ j f, 0 < f → S j f = V j f) ∧
          (∀ j, receiverWords D g c j (S j) = R j) ∧
          absoluteRowsTaylorLocalized D g κ (fun j => receiverWords D g c j (S j)) ∧
          ∀ j col, IsFiniteMeasure (S j 0 2 Fin.elim0 col).variation ∧
            ∀ E, MeasurableSet E →
              HasSum (fun o : SelectedP180ShapeHistory =>
                selectedP180PlaneOccurrenceTerm D g j
                  (receiverWords D g c j (S j)) col (.inr 1) o E)
                (S j 0 2 Fin.elim0 col E) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := routeB_receiverAbsoluteRows_of_sliceActivity P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g κ A c V D R hκ hκcap hWide hz price hPrice hSmall hSlice
  have hRows : absoluteRowsTaylorLocalized D g κ R :=
    H i g κ A c V hκ hκcap hWide hz price hPrice hSmall hSlice
  obtain ⟨S, hPos, hRecv, hSum⟩ := routeB_localizedScalarState_of_absoluteRows D g κ c V hκ hRows
  exact ⟨S, hPos, hRecv, (funext hRecv).symm ▸ hRows, hSum⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
