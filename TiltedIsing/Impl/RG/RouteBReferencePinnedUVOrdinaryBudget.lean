-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSourceOrderReserve
import TiltedIsing.Impl.Reference.NativeUVInputC3TopBareWinding

/-! # Linear ordinary activity on the pinned Route B coefficient family -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The zero-source constant coupling term of the pinned UV log has no
field-bearing part. This vanishing is inherited by the same UV family. -/
theorem RouteBReferenceOrders.PinnedViaUV.ordinary_zero
    {D : AdaptedInfraredCutoffData} {V : RouteBReferenceOrders} (hV : V.PinnedViaUV D)
    (f : ℕ) (hf : 2 ≤ f) (α : Fin f → Bool × Bool) :
    V f 0 hf Fin.elim0 α 0 = 0 := by
  ext E _
  have h := ((hV f 0 hf Fin.elim0 α 0).2 E).2
  have he : ∀ᶠ L : ℝ in atTop,
      (limUnder atTop (if hL : 0 < L then fun M =>
        let w := packet7InitialRadius D / 2
        let hT := mul_pos (packet7C3PositionScale_pos D) hL
        letI : Fact (0 < w * L) := ⟨hT⟩
        nativeUVC3TopCoefficient (w * L) w hT (packet7C3PositionScale_pos D)
          ⟨1, by norm_num⟩ 0 M 0 Fin.elim0 α (.inl ⟨0, by omega⟩) E
        else fun _ => (0 : ℂ))) = 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [dif_pos hL]
    apply Tendsto.limUnder_eq
    refine tendsto_const_nhds.congr fun M => ?_
    let w := packet7InitialRadius D / 2
    let hT := mul_pos (packet7C3PositionScale_pos D) hL
    letI : Fact (0 < w * L) := ⟨hT⟩
    rw [nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt (by omega)
      (w*L) w hT (packet7C3PositionScale_pos D) ⟨1, by norm_num⟩ 0 M
      Fin.elim0 α (.inl ⟨0, by omega⟩), VectorMeasure.zero_apply]
  exact (tendsto_nhds_unique h (tendsto_const_nhds.congr' (he.mono fun _ hE => hE.symm)))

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

/-- At the selected field price, the uniform compact ordinary variation
is linear in the modulus of the unit-symbol coupling. -/
theorem routeBReferenceOrders_ordinaryMass_linear_of_compactUV
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ η > 0, ∀ a : ℝ, 0 < a → ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (V : RouteBReferenceOrders), V.PinnedViaUV D →
      ∀ {u : ℝ}, 0 ≤ u → u ≤ γ →
      (∑' f : ℕ, ENNReal.ofReal (a^f) * ∑' r : ℕ, ENNReal.ofReal (u^r) *
        (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
          (fun χ α => V f 0 hf χ α r) else 0)) ≤ ENNReal.ofReal (C*u) := by
  obtain ⟨η, hη, hMass⟩ := routeBReferenceOrders_sourceOrderMass_of_compactUV K hK hpos 0
  refine ⟨η, hη, ?_⟩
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
