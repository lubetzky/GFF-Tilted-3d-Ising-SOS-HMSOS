-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSignedSubsetWindingMass
public import TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The one-vertex ordinary Wick defect retains the volume factor
while the proper contraction gains the unary degree reserve. -/
theorem selectedWardOrdinaryUnaryPretrim_winding_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ C η c κ₀ : ℝ, 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
        (a A : ℝ), 0 ≤ a → 0 < A → a+A/4 ≤ A → Γ ≤ (A/4)^2 →
      let E := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂U.variation
      E < ⊤ →
      let row (G : NativePositionShellGeometry) (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient G 0 (fun _ => dirs) (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => 1) 1
      (∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions fun _ => dirs))) *
          ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z)
            ∂(row (nativePositionShellGeometryT D g j L) K -
              row (nativePositionShellGeometryP D g j) K).variation) ≤
        ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (R*L))) *
          (ENNReal.ofReal ((Real.sqrt R)^f*R^(ordinaryJetOrder dirs)) * E) *
          ENNReal.ofReal ((16*Γ/A^2)*A^f) := by
  obtain ⟨B, Γ, C, η, c, κ₀, _, hΓ, hC, hη, hc, hκ₀, hWind⟩ :=
    selectedWardRetainedSubset_signedWinding_engineeringMass P
  refine ⟨Γ, C, η, c, κ₀, hΓ, hC, hη, hc, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ κ hκ hcap f hf hpos β dirs hdirs U _ a A ha hA hres hgram E hE row
  let W := ENNReal.ofReal (C*Real.exp (-c*Real.sqrt (R*L))) *
    (ENNReal.ofReal ((Real.sqrt R)^f*R^(ordinaryJetOrder dirs)) * E)
  let cost (K : NativePositionProperUnarySubset β) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
      ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)
  calc
    _ ≤ ∑' K, W*cost K := by
      refine ENNReal.tsum_le_tsum fun K => ?_
      letI : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
      have h := hWind i g j hz L hL κ hκ hcap K.val 0 (fun _ => dirs) (fun _ => hdirs)
        (fun l : Fin 0 => ⟨0,l⟩) (fun _ => 1) 1 a ha (fun _ => U) (fun _ => hE)
        (fun _ => ⟨.inl ⟨0,hpos⟩⟩)
      change _ ≤ ENNReal.ofReal ((2*((0 : ℕ) : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
        ((∏ _ : Fin 1, E) *
          (‖(1 : ℂ) * ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∏ _ : Fin 1, (1 : ℂ)^(f/2)‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, f) *
              R^(∑ _ : Fin 1, ordinaryJetOrder dirs)/R^(2*0 : ℕ))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.val.degree * B^0 * Γ^(K.val.pairs-0)))) at h
      refine h.trans_eq ?_
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
        inv_one, one_pow, one_mul, enorm_one, pow_zero, Nat.mul_zero, div_one, Nat.sub_zero,
        mul_zero, zero_add, mul_one, W, cost]
      ac_rfl
    _ = W*(∑' K, cost K) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (planeUnary_reserve hf a A Γ hA ha
      (zero_le_one.trans hΓ) hres hgram)

end TiltedIsing.Impl.RG.Weak51.WardMerger
