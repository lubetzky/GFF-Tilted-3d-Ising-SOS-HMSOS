-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingWickColumns
import TiltedIsing.Impl.RG.RouteBReferenceReceivingWickRootWeight

/-! # The Wick sum on the receiving columns with their signed weights -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

universe u v

/-- A tested Wick sum on the signed input is the sum of the two tested
column series with their respective root factors. -/
theorem routeBTestMarkedWick_hasSum_of_weightedColumns
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ cap > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ cap →
      ∀ {I J K : Fin 2 → Type u}
        (O : NativePositionWordLabels I) (L : NativePositionWordLabels J)
        (M : NativePositionWordLabels K)
        (U : ∀ l : I 0, VectorMeasure ((Fin (O.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : NativePositionWords L) (Z : NativePositionWords M) (a b : ℂ),
        let S := nativePositionSumWordLabels L M
        let H := nativeColumnLabels O S
        let F : NativePositionWords H := nativeColumnWords O S U (nativePositionSumWords V Z 1)
        let F' : NativePositionWords H := nativeColumnWords O S U (nativePositionSumWords (A := L) (B := M) (a • V) (b • Z) 1)
        (∀ m l k, (H.directions m l k).length ≤ 2) →
        (∀ m l, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(F m l).variation) < ⊤) →
        ∀ {E : Type v} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
          (test : RouteBMarkedWickTest E) {x y : E},
          HasSum (routeBTestMarkedWick (nativeColumnLabels O L)
            (nativeColumnWords O L U (V 1)) D g j (fun n c d row => test n c d (a • row))) x →
          HasSum (routeBTestMarkedWick (nativeColumnLabels O M)
            (nativeColumnWords O M U (Z 1)) D g j (fun n c d row => test n c d (b • row))) y →
          HasSum (routeBTestMarkedWick H F' D g j test) (x+y) := by
  obtain ⟨cap, hCap, hWeight⟩ := routeB_markedWickRows_rootWeight_of_weighted P
  refine ⟨cap, hCap, ?_⟩
  intro i g j D R hz κ hκ hcap I J K O L M U V Z a b S H F F' hDirs hMass E _ _ _ test x y hL hR
  let weight (l : J 1 ⊕ K 1) := l.elim (fun _ => a) (fun _ => b)
  have hZero (l : I 0) : F' 0 l = F 0 l := rfl
  have hOne (l : J 1 ⊕ K 1) : F' 1 l = weight l • F 1 l := by cases l <;> rfl
  have hRow := hWeight i g j hz κ hκ hcap H F F' weight hZero hOne hDirs hMass
  have hSum := routeBTestMarkedWick_hasSum_join_nativeColumns O L M U V Z D g j
    (fun n c d row => test n c d (a • row)) (fun n c d row => test n c d (b • row)) hL hR
  refine hSum.congr_fun fun t => ?_
  unfold routeBTestMarkedWick
  rw [hRow t]
  cases t.1.2 0 <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
