-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneProfileProduct
public import TiltedIsing.Impl.RG.RouteBReferencePricedSuccessor
import TiltedIsing.Impl.RG.RouteBReferenceProjectionActivity

/-! # Tested sums of the projected Route B plane rows -/

public section

open MeasureTheory TiltedIsing.Impl.Height
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open PlaneContract

/-- The bounded-order incoming slices give absolute summability of
the actual tested plane shapes after the exterior projection. -/
theorem packet9RouteBReferencePlaneTest_of_preparedSlices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ C cap : ℝ, 0 < C ∧ 0 < cap ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j m : ℕ)
      (κ A : ℝ) (B : SelectedPlaneWords) (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
      let D := packet7C3SelectedChart P i
      let M := m+1
      0 ≤ κ → κ ≤ cap → 0 < A → 32 * Real.sqrt (384 / Real.pi^2) ≤ A →
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (price : ℕ → ℝ), (∀ q, 0 ≤ price q) → C * (2 * price 0) < 1 →
      (∀ f n, n ≤ M →
        (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
          boundedSourceInputActivity M κ (2*A) 1 j B ⟨f,n,z⟩) ≤ ENNReal.ofReal (price n)) →
      let U : SelectedPlaneWords := fun f n β col =>
        ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
          (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
            (fun x => x ∘ Sum.map π.symm id)
      let Shape := SelectedPlaneShape (m := M) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
      let ν (s : (Fin M → Fin 3) × Shape) := selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
      let test (s : (Fin M → Fin 3) × Shape) (x : Pos 0 M) (z : Plane) :=
        ∏ l, packet9TransportedSourceR (fun r _ => if r = s.1 l then 1 else 0) (a l) k true
          (z + physical D (x (.inr l)))
      let F s := (-1 : ℂ)^M * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, (∫ z, test s x z) ∂[ContinuousLinearMap.mul ℝ ℂ; ν s]
      (∀ s, IsFiniteMeasure (ν s).variation ∧
        Integrable (Function.uncurry (test s)) ((ν s).variation.prod volume)) ∧
        Summable (fun s => ‖F s‖) := by
  classical
  obtain ⟨C,cap,hC,hCap,hHistory⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  refine ⟨C,cap,hC,hCap,?_⟩
  intro i g j m κ A B a k D M hκ hκcap hA hWide hz price hPrice hSmall hSlice U Shape ν test F
  have hProjected (f n : ℕ) (hn : n ≤ M) :
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity M κ (2*A) 1 j U ⟨f,n,z⟩) ≤ ENNReal.ofReal (price n) :=
    (packet9RouteBReferenceProjection_sliceActivity_le B M f n j κ (2*A) 1).trans (hSlice f n hn)
  obtain ⟨δ,hδ,hAct,_⟩ := boundedSourceActivity_of_doubleRadius_from_slices M C κ A j U
    hC.le price hPrice hSmall hProjected
  have hInput := boundedSourceInputMass_of_activity M j κ A δ U hκ hA hδ hAct
  refine packet9RouteBReferencePlaneTest_summable_of_shapeVariation D g j m U a k ?_
  intro col
  let β : Fin 0 → SelectedPlaneLeg := Fin.elim0
  let o : Fin 0 ⊕ Fin M := .inr 0
  obtain ⟨K,t,hK,ht,hGeo⟩ := boundedSourceGeometric_of_sliceActivity M C κ A j U hC.le
    hA hWide price hPrice hSmall hProjected β col le_rfl
  let : Nonempty (Fin 0 ⊕ Fin M) := ⟨o⟩
  have hRow (d : Shape) : (ν (col,d)).variation Set.univ ≤ shapeMajorant C κ j U col d := by
    refine le_trans ?_ ((hHistory i (g : ℂ) j M κ U hκ hκcap hz hInput β col o le_rfl d).2)
    simpa only [lintegral_one] using
      (lintegral_mono (μ := (ν (col,d)).variation)
        (fun x => referencePlanar_steinerWeight_one_le κ hκ (((2 : ℝ)^j)⁻¹ • x)))
  refine (ENNReal.tsum_le_tsum hRow).trans_lt ?_
  rw [← ENNReal.tsum_fiberwise _ (fun d : Shape => d.r)]
  refine (ENNReal.tsum_le_tsum hGeo).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top hK (tsum_geometric_lt_top.mpr ht)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
