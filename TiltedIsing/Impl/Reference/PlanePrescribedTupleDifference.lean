-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedEngineeringDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.Reference.LabelledOrderBudget
import Mathlib.Tactic

/-! # Summing a ratio change over retained subsets of a connected tuple -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At a fixed connected tuple the retained subsets use the usual branching
reserve. The ratio change costs one factor times the order polynomial. -/
theorem selectedPositionPlaneConnectedTuple_engineeringDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (β : ∀ i, Fin (f i) → Bool × Bool) (hr : 0 < r)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a A : ℝ),
        0 ≤ a → a + 4 * Real.sqrt Γ ≤ A →
        let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
        (∀ i, Win i < ⊤) →
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let ν z (K : NativePositionRetainedSubset f β) :=
          K.coefficient (nativePositionShellGeometryPAtRatio D j z) root dirs keepSource U inputScale orderFactor
        (∑' K : NativePositionRetainedSubset f β,
          ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
            ∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂(ν z K - ν z' K).variation) ≤
          (∏ k, Win k) * (‖factor‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ENNReal.ofReal (((r-1).factorial : ℝ) / 4^(r+1) * (B/Γ)^r * A^(∑ k, f k)) *
          ENNReal.ofReal ((5*r+8) * ‖z-z'‖) := by
  classical
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hBound⟩ :=
    selectedPositionPlaneRetainedSubset_engineeringDifference_of_inputMass P
  refine ⟨B, Γ, κ₀, hB, hΓ, hκ₀, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap r m f src β hr root dirs hDirs hSlots keepSource U inputScale orderFactor
    a A ha hReserve Win hWin factor ν
  let Slots := ∀ i, Finset (Fin (f i))
  let slots : NativePositionRetainedSubset f β → Slots := NativePositionRetainedSubset.slots
  have hInjective : Function.Injective slots := by
    rintro ⟨K, _, _, _⟩ ⟨K', _, _, _⟩ h
    change K = K' at h
    subst K'
    rfl
  let : Fintype (NativePositionRetainedSubset f β) := Fintype.ofInjective slots hInjective
  let Cost (S : Slots) :=
      ENNReal.ofReal (a^(∑ i, (S i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - (S i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal B)^r * ENNReal.ofReal (Γ^((∑ i, (f i - (S i).card))/2 - r)))
  let Common :=
    (∏ k, Win k) * (‖factor‖ₑ *
      ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) * R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)))
  have hPair (K : NativePositionRetainedSubset f β) :
      (∑ l, (f l - (K.slots l).card))/2 = K.pairs := by
    let p := Classical.choice (centeredProjected_placement_exists K.slots)
    rw [← p.property.2, referenceUV_torusPlaced_sum_capacity β p.val K.balanced]
    change (2 * K.pairs) / 2 = K.pairs
    omega
  have hEach (K : NativePositionRetainedSubset f β) :=
    hBound i g j z z' hg hz hz' κ hκ hcap K root dirs hDirs hSlots keepSource U inputScale orderFactor a ha hWin
  let S := ENNReal.ofReal ((5*r+8) * ‖z-z'‖)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ K : NativePositionRetainedSubset f β, (Common * Cost (slots K)) * S := by
      apply Finset.sum_le_sum
      intro K _
      refine (hEach K).trans_eq (congrArg (· * S) ?_)
      let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞)
      change Common * (Tree * ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r))) =
        Common * Cost (slots K)
      apply congrArg (Common * ·)
      change Tree * ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)) =
        ENNReal.ofReal (a^(∑ l, (K.slots l).card)) *
          (Tree * (ENNReal.ofReal B)^r *
            ENNReal.ofReal (Γ^((∑ l, (f l - (K.slots l).card))/2 - r)))
      rw [← K.degree_eq, hPair K, ENNReal.ofReal_mul (q := Γ^(K.pairs-r)) (by positivity),
        ENNReal.ofReal_mul (q := B^r) (by positivity), ENNReal.ofReal_pow hB.le]
      ac_rfl
    _ = (Common * ∑ K : NativePositionRetainedSubset f β, Cost (slots K)) * S := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (Common * ∑ a : Slots, Cost a) * S := by
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' le_rfl
      exact Finset.sum_le_sum_of_injOn slots
        (fun _ _ _ _ h => hInjective h) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
    _ ≤ _ := by
      apply mul_le_mul' _ le_rfl
      apply mul_le_mul' le_rfl
      simpa only [Cost, Nat.add_sub_cancel, show r+1-2 = r-1 by omega] using
        referenceUV_torusShell_retainedSelectionReserve_sharp (by omega : 2 ≤ r+1)
          f Γ B a A hΓ hB.le ha hReserve

end TiltedIsing.Impl.Reference.Packet7R1
