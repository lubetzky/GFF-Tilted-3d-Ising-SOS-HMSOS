-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedCarryMass
public import TiltedIsing.Impl.RG.WardAbsoluteSubsetMass
public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
import all TiltedIsing.Impl.Reference.PositionPlaneUnaryBudget
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TiltedIsing.Impl.RG.Packet3

private theorem rootedUnary_degreeReserve (ζ : ℂ) (hζ : ‖ζ‖ ≤ 201/200)
    (ρ : ℝ) (hρ : 0 < ρ) {f : ℕ} (hf : Even f) :
    ‖ζ ^ (f/2)‖ * ((99/100)*ρ)^f ≤ ρ^f := by
  obtain ⟨n, rfl⟩ := hf
  rw [norm_pow, show (n+n)/2 = n by omega, ← two_mul, pow_mul, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ (201/200) * ((99/100)*ρ)^2 := mul_le_mul_of_nonneg_right hζ (sq_nonneg _)
    _ ≤ ρ^2 := by nlinarith only [sq_nonneg ρ]

/-- In rooted engineering units the proper unary rows pay one contraction
reserve. The outgoing scale and the incoming field divisor are both
included in the estimate. -/
theorem selectedRootedProperUnary_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 →
      ∀ (L : ℝ) (_ : 0 < L),
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {f m : ℕ} [NeZero m] (hf : Even f) (β : Fin f → Bool × Bool)
        (dirs : Fin f → List (Fin 2)), (∀ l, (dirs l).length ≤ 2) →
      ∀ (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation]
        (ρ : ℝ), 0 < ρ → Γ ≤ (((99/100)*ρ)/4)^2 →
      let ν (K : NativePositionProperUnarySubset β) :=
        K.val.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
          (fun l => ⟨0,l⟩) (fun _ => U) (fun _ => (nativeDivisor D g j)⁻¹) 1
      (∀ K, IsFiniteMeasure (ν K).variation) ∧
      (∑' K : NativePositionProperUnarySubset β,
        rootedJetMass T κ ρ (R/2) (K.val.directions (fun _ => dirs)) (ν K)) ≤
          ENNReal.ofReal (16*Γ/((99/100)*ρ)^2) * rootedJetMass T κ ρ R dirs U := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hU⟩ := selectedWardAbsoluteSubset_engineeringMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hL T _ _ _ κ hκ hcap f m _ hf β dirs hDirs U _ ρ hρ hGram ν
  let a := (5/7 : ℝ)*ρ
  let σ := (99/100 : ℝ)*ρ
  let ζ := (nativeDivisor D g j)⁻¹
  have hR : 0 < R := by dsimp only [R]; positivity
  have hT : 0 < T := Fact.out
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hRes : a + σ/4 ≤ σ := by dsimp only [a, σ]; linarith
  let Win := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂U.variation
  let E := Win * ‖ζ^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let cost (K : NativePositionProperUnarySubset β) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f-(K.val.slots l).card)) : ℝ≥0∞) *
      ENNReal.ofReal (a^K.val.degree * Γ^K.val.pairs)
  let : ∀ _ : Fin 1, IsFiniteMeasure U.variation := fun _ => inferInstance
  have hK (K : NativePositionProperUnarySubset β) := hU i g j (hz.trans (by norm_num)) L hL
    κ hκ hcap (src := fun _ => m) K.val 0 (fun _ => dirs) (fun _ => hDirs)
    (fun (l : Fin m) => ⟨0,l⟩) (fun _ => ζ) 1 a ha (fun _ => U)
  refine ⟨fun K => (hK K).1, ?_⟩
  have hMass : (∑' K : NativePositionProperUnarySubset β,
      ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
          R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(ν K).variation) ≤
      E * ENNReal.ofReal ((16*Γ/σ^2)*σ^f) := by
    calc
      _ ≤ ∑' K, E * cost K := by
        refine ENNReal.tsum_le_tsum fun K => (hK K).2.trans_eq ?_
        let Tree := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun l => f-(K.val.slots l).card)) : ℝ≥0∞)
        change (∏ _ : Fin 1, Win) *
          (‖(1 : ℂ) * ((Nat.factorial 0 : ℕ) : ℂ)⁻¹ * ∏ _ : Fin 1, ζ^(f/2)‖ₑ *
            ENNReal.ofReal ((Real.sqrt R)^(∑ _ : Fin 1, f) *
              R^(∑ _ : Fin 1, ordinaryJetOrder dirs) / R^(2*0 : ℕ))) *
          (Tree * ENNReal.ofReal (a^K.val.degree * B^0 * Γ^(K.val.pairs-0))) = E * cost K
        simp only [Fin.prod_univ_one, Fin.sum_univ_one, Nat.factorial_zero, Nat.cast_one,
          inv_one, one_mul, pow_zero, Nat.mul_zero, div_one, Nat.sub_zero, mul_one]
        dsimp only [E, cost, Tree]
        ac_rfl
      _ = E * ∑' K, cost K := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul' le_rfl (planeUnary_reserve hf a σ Γ hσ ha
        (zero_le_one.trans hΓ) hRes hGram)
  have hA : ρ * Real.sqrt (R/2) ≤ a * Real.sqrt R := by
    rw [Real.sqrt_div hR.le]
    have hS : (7/5 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hInv : (Real.sqrt 2)⁻¹ ≤ (5/7 : ℝ) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num : (0 : ℝ) < 5/7)]
      convert hS using 1 <;> norm_num
    dsimp only [a]
    rw [div_eq_mul_inv]
    calc
      _ = (ρ * Real.sqrt R) * (Real.sqrt 2)⁻¹ := by ring
      _ ≤ (ρ * Real.sqrt R) * (5/7) := mul_le_mul_of_nonneg_left hInv (by positivity)
      _ = _ := by ring
  have hζ : ‖ζ^(f/2)‖ * σ^f ≤ ρ^f :=
    rootedUnary_degreeReserve ζ (nativeDivisor_inv_norm_le_of_smallStepRatio D g j hz) ρ hρ hf
  calc
    _ ≤ ∑' K : NativePositionProperUnarySubset β,
        ENNReal.ofReal ((a*Real.sqrt R)^K.val.degree *
            R^(ordinaryJetOrder (K.val.directions (fun _ => dirs)))) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(ν K).variation := by
      refine ENNReal.tsum_le_tsum fun K => mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
      · gcongr
        linarith
      · exact lintegral_mono fun y =>
          referencePlanar_scaledTorusSteinerWeight_mono T (R/2) R κ hT
            (half_pos hR) hR (by linarith) hκ y
    _ ≤ Win * ‖ζ^(f/2)‖ₑ * ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) *
        ENNReal.ofReal ((16*Γ/σ^2)*σ^f) := hMass
    _ = ENNReal.ofReal (16*Γ/σ^2) * (ENNReal.ofReal (‖ζ^(f/2)‖ * σ^f) *
        (ENNReal.ofReal ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) * Win)) := by
      simp only [← ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ 16*Γ/σ^2),
        ENNReal.ofReal_mul (norm_nonneg (ζ^(f/2)))]
      ac_rfl
    _ ≤ _ := by
      refine mul_le_mul' le_rfl ?_
      unfold rootedJetMass
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      calc
        _ ≤ ρ^f * ((Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) :=
          mul_le_mul_of_nonneg_right hζ (by positivity)
        _ = _ := by rw [mul_pow, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.WardMerger
