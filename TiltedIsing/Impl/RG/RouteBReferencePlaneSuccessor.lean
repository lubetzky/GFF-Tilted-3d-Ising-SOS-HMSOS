-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceHistoryIntegrability
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity

/-! # Finite signed plane coefficients at a Route B shell successor -/

public section

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- Bounds on the ordered input slices at the double field price and an
ordinary-sector reserve give a finite successor coefficient at each source
length through `M`. The sum uses the actual placed Wick rows. -/
theorem packet9RouteBReferencePlaneSuccessor_of_inputSlices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j M : ℕ)
        (κ A : ℝ) (B : SelectedPlaneWords),
        0 ≤ κ → κ ≤ κ₀ → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
        let D := packet7C3SelectedChart P i
        ‖nativeStepRatio D g j‖ ≤ 1 / 2 →
        ∀ (U : ℕ → ℝ), (∀ m, 0 ≤ U m) → C * (2 * U 0) < 1 →
        (∀ f n, n ≤ M →
          (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ (2*A) 1 j B ⟨f,n,z⟩)
            ≤ ENNReal.ofReal (U n)) →
        ∀ {f n : ℕ} (out : Fin f → SelectedPlaneLeg) (col : Fin n → Fin 3)
          (anchor : Fin f ⊕ Fin n), n ≤ M →
          ∃ T : VM f n, IsFiniteMeasure T.variation ∧
            (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y) ∂T.variation) < ⊤ ∧
            ∀ E, HasSum (fun d : SelectedPlaneShape (m := n) out =>
              selectedPlaneOccurrenceRow d D g j B col anchor E) (T E) := by
  obtain ⟨C, κ₀, hC, hκ₀, hHistory⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro i g j M κ A B hκ hCap hA hLarge D hz U hU hSmall hSlice f n out col anchor hn
  have hInput f' n' (hf' : Even f') (hf₂ : 2 ≤ f') (hn' : n' ≤ M)
      (β : Fin f' → SelectedPlaneLeg) (c : Fin n' → Fin 3) :
      IsFiniteMeasure (B f' n' β c).variation ∧
        (∫⁻ y, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • y)
          ∂(B f' n' β c).variation) < ⊤ := by
    let R := ((2 : ℝ)^j)⁻¹
    let K := ∑ i, (selectedPlaneDirections (β i)).length
    let w := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(B f' n' β c).variation
    let a := (2 * A * Real.sqrt R)^f' * R^(K+n') / R^2 * (1 : ℝ)^n' / n'.factorial
    have hR : 0 < R := by unfold R; positivity
    have ha : 0 < a := by unfold a; positivity
    have hSingle := (ENNReal.le_tsum (β, c)).trans_lt
      ((hSlice f' n' hn').trans_lt ENNReal.ofReal_lt_top)
    change boundedSourceInputActivity M κ (2*A) 1 j B ⟨f',n',β,c⟩ < ⊤ at hSingle
    have hFinite : ENNReal.ofReal a * w < ⊤ := by
      have hSector : Even f' ∧ 0 < f' ∧ n' ≤ M := ⟨hf', by omega, hn'⟩
      rw [boundedSourceInputActivity, if_pos hSector] at hSingle
      exact hSingle
    have hw : w < ⊤ := by
      by_contra! hw
      simp [top_le_iff.mp hw, ENNReal.ofReal_ne_zero_iff.mpr ha] at hFinite
    let : Nonempty (Fin f' ⊕ Fin n') := ⟨Sum.inl ⟨0, by omega⟩⟩
    have hle : (B f' n' β c).variation Set.univ ≤ w := by
      simpa only [lintegral_one] using
        lintegral_mono (fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y))
    exact ⟨⟨hle.trans_lt hw⟩, hw⟩
  obtain ⟨K, t, hK, ht, hGeo⟩ :=
    boundedSourceGeometric_of_sliceActivity M C κ A j B hC.le hA hLarge U hU hSmall hSlice
      out col hn
  have hMass : (∑' d : SelectedPlaneShape (m := n) out, shapeMajorant C κ j B col d) < ⊤ := by
    rw [← ENNReal.tsum_fiberwise _ (fun d : SelectedPlaneShape (m := n) out => d.r)]
    refine (ENNReal.tsum_le_tsum hGeo).trans_lt ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top hK (tsum_geometric_lt_top.mpr ht)
  obtain ⟨T, hFinite, hWeight, hSum⟩ := packet9RouteBReferenceSuccessor_of_summableShapes
    D g j B out col anchor hκ
    (fun d => (hHistory i g j M κ B hκ hCap hz hInput out col anchor hn d).2) hMass
  exact ⟨T, hFinite, hWeight.trans_lt hMass, hSum⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
end
