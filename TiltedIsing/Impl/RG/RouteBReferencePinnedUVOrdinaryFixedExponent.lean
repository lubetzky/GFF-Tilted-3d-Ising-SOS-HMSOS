-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSourceOrderFixedExponent

/-! # Ordinary activity at a fixed spatial exponent -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem routeB_weightedPower_tsum_le_of_zero (F : ℕ → ℝ≥0∞) (hF : F 0 = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxy : x ≤ y) :
    (∑' r, ENNReal.ofReal (x^r) * F r) ≤
      ENNReal.ofReal (x/y) * ∑' r, ENNReal.ofReal (y^r) * F r := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  cases r with
  | zero => simp [hF]
  | succ r =>
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg hx hy.le)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [pow_succ', pow_succ', ← mul_assoc, div_mul_cancel₀ _ hy.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy r) hx

/-- The compact ordinary activity bound at a prescribed UV exponent. -/
theorem routeBReferenceOrders_ordinaryMass_linear_of_compactUV_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (η : ℝ) (hη : 0 < η)
    (hshell : 2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : 2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : 2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∀ a : ℝ, 0 < a → ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (V : RouteBReferenceOrders), V.PinnedViaUV D →
      ∀ {u : ℝ}, 0 ≤ u → u ≤ γ →
      (∑' f : ℕ, ENNReal.ofReal (a^f) * ∑' r : ℕ, ENNReal.ofReal (u^r) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => V f 0 hf χ α r) else 0)) ≤ ENNReal.ofReal (C*u) := by
  have hMass := routeBReferenceOrders_sourceOrderMass_of_compactUV_of_exponent
    K hK hpos 0 η hη hshell htf htt hbf hbt
  intro a ha
  obtain ⟨price, hPrice, γ, hγ, C, hC, hAt⟩ := hMass a ha
  refine ⟨γ, hγ, C/γ, div_pos hC hγ, ?_⟩
  intro D hw V hV u hu hγu
  let F (f r : ℕ) := if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
    (fun χ α => V f 0 hf χ α r) else 0
  have hF (f : ℕ) : F f 0 = 0 := by
    by_cases hf : 2 ≤ f
    · have hZero (χ : Fin 0 → Bool) (α : Fin f → Bool × Bool) :
          V f 0 hf χ α 0 = 0 := Subsingleton.elim χ Fin.elim0 ▸ hV.ordinary_zero f hf α
      simp [F, hf, nativeUVFamilyMass, hZero]
    · simp [F, hf]
  have hγBound : (∑' f, ENNReal.ofReal (a^f) * ∑' r, ENNReal.ofReal (γ^r) * F f r) ≤
      ENNReal.ofReal C := by
    simpa only [F, pow_zero, mul_one] using hAt D hw V (fun f hf χ α r E => (hV f 0 hf χ α r).2 E)
  change (∑' f, ENNReal.ofReal (a^f) * ∑' r, ENNReal.ofReal (u^r) * F f r) ≤ _
  refine (ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl
    (routeB_weightedPower_tsum_le_of_zero (F f) (hF f) hu hγ hγu)).trans ?_
  simp_rw [mul_left_comm (ENNReal.ofReal (a^_)) (ENNReal.ofReal (u/γ))] 
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl hγBound).trans_eq ?_
  rw [← ENNReal.ofReal_mul (div_nonneg hu hγ.le)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
