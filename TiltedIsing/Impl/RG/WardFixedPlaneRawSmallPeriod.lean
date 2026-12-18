-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawShellReserve
import all TiltedIsing.Impl.RG.WardFixedPlaneRawShellInputMass
import all TiltedIsing.Impl.RG.WardFixedPlaneRawWrappedTail
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnarySum

/-! # The bounded physical-period part of the unit recursion -/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

private theorem mass_torusWrap_le_input
    (T a : ℝ) [Fact (0 < T)] (ht : 0 < T) (ha : 0 < a)
    (κ F R : ℝ) (hR : 0 ≤ R) (n h : ℕ) (hn : h ≤ n) :
    let C := nativeUVC3PinnedTorusInputs T a ht ha unitTop h n
    let P := nativeUVC3PinnedWrappedPlaneInputs T a unitTop h n
    let W (r q f : ℕ) := nativeUVC3PinnedInputMass T κ F C r q f +
      nativeUVC3PinnedInputMass T κ F P r q f
    mass T κ F R (tor T a ht ha unitTop h n) +
        mass T κ F R (wrap T (pl a unitTop h n)) ≤
      referenceUV_uvJointMass (ENNReal.ofReal R) 0 W := by
  classical
  intro C P W
  rw [uvJointMass_at_zero_source]
  unfold mass
  simp only [← ENNReal.tsum_add]
  rw [ENNReal.tsum_comm]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) _)
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
  by_cases hf : 2 ≤ f
  swap
  · simp [W, hf, nativeUVC3PinnedInputMass]
  by_cases he : Even f
  · have hp : 0 < f := by omega
    have hr : 0 < r+2 := by omega
    have hχ : (default : Fin 0 → Bool) = Fin.elim0 := Subsingleton.elim _ _
    simp only [W, nativeUVC3PinnedInputMass, ite_eq_left (And.intro hf he), Fintype.sum_unique,
      C, P, nativeUVC3PinnedTorusInputs, nativeUVC3PinnedWrappedPlaneInputs, Nat.add_zero,
      dite_eq_left hp, ite_eq_left hr, hχ, dite_eq_left hf, tor, wrap, pl,
      referencePlanar_firstSlot_eq f hf, ENNReal.ofReal_pow hR]
    exact le_of_eq (by simp only [mul_add]; ac_rfl)
  · have ho := Nat.not_even_iff_odd.mp he
    have htor (S : ℝ) [Fact (0 < S)] (hs : 0 < S) (β : Fin f → Bool × Bool) :
        tor S a hs ha unitTop h n f hf β r = 0 :=
      nativeUVC3TopCoefficient_eq_zero_of_odd ho S a hs ha unitTop h n (r+2) Fin.elim0 β _
    have hpl (β : Fin f → Bool × Bool) : pl a unitTop h n f hf β r = 0 := by
      have hv := vol a ha unitTop h n hn f hf β r
      have hy (k : ℕ) : sideTor a ha unitTop h n k f hf β r = 0 := by
        letI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
        exact htor _ (referencePlanar_side_pos k) β
      simp only [hy] at hv
      exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (tendsto_nhds_unique tendsto_const_nhds hv)
    have ht' (β : Fin f → Bool × Bool) := htor T ht β
    simp [hf, ht', hpl, wrap]

/-- On bounded physical periods the uniform absolute cap supplies the
whole unit error after enlarging its constant by a fixed factor. -/
theorem unitStep_le_smallPhysicalPeriod_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∃ N > 0, ∀ c : ℝ, 0 < c →
    ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R → R ≤ R₀ →
    ∀ (a : ℝ) (hak : a ∈ K) (L : ℝ) (hL : 0 < L), L ≤ 1 → 1 ≤ a*L →
    ∀ n h : ℕ, h < n →
      let T := a*L
      let ht := mul_pos (ha hak) hL
      letI : Fact (0 < T) := ⟨ht⟩
      D T a ht (ha hak) κ ε R unitTop n h ≤ 9 * D T a ht (ha hak) κ ε R unitTop n (h+1) +
        ENNReal.ofReal ((2*N*Real.exp c)*Real.exp (-c*√L)) := by
  obtain ⟨δ, hδ, R₀, hR₀, N, hN, H⟩ := unitInputCaps_on_compact K hK ha ε he hsmall
  refine ⟨δ, hδ, R₀, hR₀, N, hN, ?_⟩
  intro c hc κ R hκ hκδ hR hRR a hak L hL hL₁ hT n h hn T ht
  letI : Fact (0 < T) := ⟨ht⟩
  let F := referenceUV_fermionFugacity ε h
  have hmass (X : Rows) : mass T κ F R X ≤ mass T δ F R X := by
    unfold mass
    refine ENNReal.tsum_le_tsum fun f => ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_
    split
    · rename_i hf
      letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
      exact Finset.sum_le_sum fun β _ => lintegral_mono (referenceTorus_torusSteinerWeight_mono T hκδ)
    · exact le_rfl
  have hcap : D T a ht (ha hak) κ ε R unitTop n h ≤ ENNReal.ofReal (2*N) := by
    unfold D
    refine (mul_le_mul' le_rfl (hmass _)).trans ?_
    refine (mul_le_mul' le_rfl (mass_sub T δ F R _ _)).trans ?_
    refine (mul_le_mul' le_rfl (mass_torusWrap_le_input T a ht (ha hak) δ F R hR n h (by omega))).trans ?_
    simpa only [one_mul, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      using H R hR hRR 1 le_rfl a hak T ht hT n h (by omega)
  refine hcap.trans ((ENNReal.ofReal_le_ofReal ?_).trans le_add_self)
  rw [mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
  have hs : √L ≤ 1 := (Real.sqrt_le_sqrt hL₁).trans_eq Real.sqrt_one
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
