-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackLimit

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A connected two-source child of the moving joined track has the
signed plane coefficient of the same divided root and ordinary tuple. -/
theorem earlierJoinConnectedChild_tendsto_of_movingWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ < 1/4 →
      ∀ {I : Type} (a : NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
        {n : ℕ} (p : Fin n → I)
        (K : NativePositionRetainedSubset
          (fun k => (earlierJoinWords a ordinary p k).degree)
          (fun k => (earlierJoinWords a ordinary p k).colors)),
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R := ((2 : ℝ)^j)⁻¹
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      let planeMass {f m : ℕ} (μ : VM f m) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation
      ∀ (A : Side → VM a.degree 2) (O : Side → ∀ k : I, VM (ordinary k).degree 0)
        (cap : ℝ≥0∞), cap ≠ ⊤ →
      let rootScale := (nativeDivisor D g j)⁻¹^(a.degree/2)
      let dirs k := (earlierJoinWords a ordinary p k).dirs
      let Word (k : Fin (n+1)) := VM (earlierJoinWords a ordinary p k).degree
        (Fin.cases 2 (fun _ => 0) k)
      let V (k : Fin (n+1)) : Word k :=
        (earlierJoinWords {a with measure := rootScale • a.measure} ordinary p k).measure
      planeMass (rootScale • a.measure) < ⊤ →
      (∀ k, planeMass (ordinary (p k)).measure < ⊤) →
      (∀ᶠ L in l, mass L (rootScale • A L) ≤ cap ∧ mass L (rootScale • a.measure) ≤ cap ∧
        ∀ k, mass L (O L (p k)) ≤ cap ∧ mass L (ordinary (p k)).measure ≤ cap) →
      Tendsto (fun L => mass L (rootScale • A L - rootScale • a.measure)) l (𝓝 0) →
      (∀ k, Tendsto (fun L => mass L (O L (p k) - (ordinary (p k)).measure)) l (𝓝 0)) →
      Tendsto (fun L =>
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let child : VM K.degree 2 := (earlierJoinConnectedWord D g L.val j {a with measure := A L}
          (fun k => {ordinary k with measure := O L k}) p K).measure
        mass L (child -
          K.coefficient (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j))
            0 dirs (twoSourceTransferRootSlots n) V (fun _ => 1) 1)) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, hCut⟩ := earlierJoinConnectedWord_weightedVariation_tendsto P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ hκ hκCap D hz I a ordinary n p K Side l T R mass planeMass A O cap hCap
    rootScale dirs Word V hRoot hOrd hPrice hRootLimit hOrdLimit
  let U (L : Side) (k : Fin (n+1)) : Word k :=
    (earlierJoinWords {a with measure := rootScale • A L} (fun k => {ordinary k with measure := O L k}) p k).measure
  have hV : ∀ k, planeMass (V k) < ⊤ := by
    refine Fin.cases ?_ (fun k => ?_)
    · exact hRoot
    · exact hOrd k
  let : ∀ k, IsFiniteMeasure (V k).variation := fun k => ⟨by
    let : Nonempty (Fin (earlierJoinWords a ordinary p k).degree ⊕ Fin (Fin.cases 2 (fun _ => 0) k)) :=
      ⟨.inl ⟨0,(earlierJoinWords a ordinary p k).positive⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt (hV k)⟩
  have hBounds : ∀ᶠ L in l, ∀ k, mass L (U L k) ≤ cap ∧ mass L (V k) ≤ cap := by
    filter_upwards [hPrice] with L hL
    refine Fin.cases ?_ (fun k => ?_)
    · exact ⟨hL.1,hL.2.1⟩
    · exact hL.2.2 k
  have hLimits : ∀ k, Tendsto (fun L => mass L (U L k - V k)) l (𝓝 0) := by
    refine Fin.cases ?_ (fun k => ?_)
    · exact hRootLimit
    · exact hOrdLimit k
  exact hCut i g j κ hκ hκCap hz a ordinary p K U V cap hCap hV hBounds hLimits

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
