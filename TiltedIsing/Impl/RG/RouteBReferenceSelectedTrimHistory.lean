-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.RG.RouteBReferenceReceiverPreparedPrice
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedContactPrice
import TiltedIsing.Impl.RG.RouteBReferenceSelectedHistory
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Integrability of the Taylor-localized histories on the selected receiver -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The localized receiver's prepared degree prices pay each history after
Taylor trimming and restoration of the prescribed contacts. -/
theorem routeB_selectedTrimHistory_integrable_of_localized
    {W : CoefficientRgCompactLiquidWeightSet} {b support : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g k ρ C : ℝ) (c : Fin 3 → Bool → ℂ) (T Uord : State) (hk : 0 < k) (hρ : 0 < ρ) :
    let D := packet7C3SelectedChart P i
    (∀ j, RouteBReceiverLocalizedAt D g k ρ C 2 T Uord j) →
    ∀ j (d : SelectedP180ScalarShape) col,
      routeBReceiverHistoryIntegrable D g j (receiverWords D g c j (T j)) d col := by
  intro D hL4 j d col
  obtain ⟨_, kI, _, hkI, hHistory⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  let κ := k / Real.sqrt 2
  let a := ρ / 8
  have hκ : 0 < κ := div_pos hk (by positivity)
  have ha : 0 < a := by dsimp [a]; positivity
  have hNormalize : Real.sqrt 2 * κ = k := by dsimp [κ]; field_simp
  have hDegree : 8 * a = ρ := by dsimp [a]; ring
  let slice (f n : ℕ) (w r : ℝ) (U : SelectedPlaneWords) :=
    ∑' z : ReceiverLegs f × (Fin n → Fin 3), boundedSourceInputActivity 2 w r 1 j U ⟨f,n,z⟩
  let B := prepared D g j (T j)
  let R := receiverWords D g c j (T j)
  let A := receiverContact D g c j
  let M := 128 * ENNReal.ofReal (nativePositionPlaneTrimConstant k)
  have hContact (n : ℕ) : (∑' f, slice f n κ a A) < ⊤ := by
    by_cases hn : n = 0
    · subst n
      have hWord (f : ℕ) (β : ReceiverLegs f) (colors : Fin 0 → Fin 3) :
          A f 0 β colors = receiverContact D g 0 j f 0 β colors := by
        rcases f with _ | _ | _ | _ | _ | f <;> rfl
      have hSlice₀ (f : ℕ) : slice f 0 κ a A = slice f 0 κ a (receiverContact D g 0 j) := by
        apply tsum_congr
        intro z
        simp only [boundedSourceInputActivity, hWord]
      simp only [hSlice₀, slice, packet9RouteB_receiverOrdinaryContact_degreeSum]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top
    · exact routeB_receiverMarkedContact_activity_lt_top D g κ a c j n (Nat.pos_of_ne_zero hn)
  have hSlice (f n : ℕ) (hn : n ≤ 2) :
      slice f n κ a R ≤ M * slice f n k ρ B + slice f n κ a A := by
    by_cases hf : Even f ∧ 0 < f
    · simpa only [slice, R, B, A, M, hNormalize, hDegree] using
        routeB_receiverSliceActivity_le_of_prepared_and_contacts D g κ a c j f n T
          hf.1 hf.2 hn hκ ha.le
    · have hZero (z : ReceiverLegs f × (Fin n → Fin 3)) :
          boundedSourceInputActivity 2 κ a 1 j R ⟨f,n,z⟩ = 0 := by
        unfold boundedSourceInputActivity
        exact ite_eq_right (fun h => hf ⟨h.1, h.2.1⟩)
      simp only [slice, hZero, tsum_zero, zero_le]
  have hDegreeSum (n : ℕ) (hn : n ≤ 2) : (∑' f, slice f n κ a R) < ⊤ := by
    refine (ENNReal.tsum_le_tsum (fun f => hSlice f n hn)).trans_lt ?_
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) ((hL4 j).2.2.1 n hn),
      hContact n⟩
  let κ' := min κ kI
  have hκ' : 0 < κ' := lt_min hκ hkI
  apply (hHistory i g j 2 κ' R hκ'.le (min_le_right ..) (hL4 j).1 ?_
    Fin.elim0 col (.inr 1) le_rfl d).1
  intro f n he hf hn β colors
  have hSpatial := packet9RouteB_jointDegreeSum_spatial_lt_top R κ a ha j 2 f n (by omega) he hn
    (hDegreeSum n hn) β colors
  let : Nonempty (Slots f n) := ⟨.inl ⟨0, by omega⟩⟩
  exact ⟨complexMeasure_isFiniteMeasure_variation _,
    (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ κ' (min_le_left ..) _).trans_lt
      hSpatial⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
