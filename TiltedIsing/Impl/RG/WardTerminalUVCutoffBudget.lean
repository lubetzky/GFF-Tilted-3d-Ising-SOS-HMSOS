-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopUniformMass
public import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite ultraviolet mass and the closed-disc vacuum guard needed
by the tested Ward merger hold on the same compact chart family. -/
theorem packet8Ward_terminalUVCutoffBudget_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K ⊆ Ioi 0)
    (d₀ ε : ℝ) (hd₀ : 0 < d₀) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ₀ d G Z C : ℝ, 0 < κ₀ ∧ 0 < d ∧ 0 < G ∧ 0 < Z ∧ 0 < C ∧
    ∀ κ : ℝ, κ ≤ κ₀ → ∀ (D : AdaptedInfraredCutoffData),
    let s := packet7InitialRadius D / 2
    let Q := packet7C3Parameters D
    ∀ (hw : s ∈ K), d₀ ≤ Q.discriminant →
    ∀ (g : ℝ), ‖(g : ℂ)‖ < d →
      ‖(g : ℂ) / (Q.discriminant : ℂ)‖ₑ ≤ ENNReal.ofReal G ∧
      ∀ᶠ L : Ici (1 : ℝ) in atTop,
        let T := s*L.val
        let hs := hKpos hw
        let hT := mul_pos hs (zero_lt_one.trans_le L.property)
        letI : Fact (0 < T) := ⟨hT⟩
        1 ≤ T ∧ ∀ᶠ N : ℤ in atTop, ∃ (k : ℤ) (M : ℕ) (top : NativeUVC3TopDilation),
          N = (M : ℤ)+k+1 ∧ (2 : ℝ)^k ≤ s ∧ 1 ≤ M ∧
          (∀ n, Q.uvCutoff L.val N n = nativeUVC3TopCutoff T top M n) ∧
          (∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
            scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile (packet7InitialRadius D)
              packet7Gaussian (x*g) L.val N) ≠ 0) ∧
          referenceUV_uvJointMass (ENNReal.ofReal G) (ENNReal.ofReal Z)
            (nativeUVC3TopSteinerInputMass T s hT hs top M 0 κ ε⁻¹) ≤ ENNReal.ofReal C := by
  obtain ⟨κ₀,hκ₀,Z,hZ,G,hG,C,hC,hMass⟩ := nativeUVC3Top_uniformComparison_on_compact K hK hKpos ε hε hsmall
  obtain ⟨v,hv,hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc K hK hKpos d₀ hd₀
  let d := min (v/2) (d₀*G)
  refine ⟨κ₀,d,G,Z,C,hκ₀,lt_min (half_pos hv) (mul_pos hd₀ hG),hG,hZ,hC,?_⟩
  intro κ hκ D s Q hw hDisc g hg
  have hs : 0 < s := hKpos hw
  have hDiscPos := hd₀.trans_le hDisc
  refine ⟨?_, ?_⟩
  · rw [← ofReal_norm, norm_div, Complex.norm_of_nonneg hDiscPos.le]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ hDiscPos).mpr ((hg.le.trans (min_le_right ..)).trans
      ((mul_le_mul_of_nonneg_right hDisc hG.le).trans_eq (mul_comm _ _)))
  obtain ⟨L₀,N₀,hVac⟩ := hVac D hw hDisc
  obtain ⟨_,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [eventually_ge_atTop (⟨max 1 (max L₀ (1/s)), le_max_left ..⟩ : Ici (1 : ℝ))] with L hL
  let T := s*L.val
  have hLp : 0 < L.val := zero_lt_one.trans_le L.property
  have hTp : 0 < T := mul_pos hs hLp
  letI : Fact (0 < T) := ⟨hTp⟩
  have hLT : 1 ≤ T := by
    have h := (le_max_right L₀ (1/s)).trans ((le_max_right (1 : ℝ) _).trans hL)
    simpa only [T, mul_comm] using (div_le_iff₀ hs).mp h
  refine ⟨hLT, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ (k+2))] with N hN
  let M := (N-k-1).toNat
  have hMN : (M : ℤ) = N-k-1 := Int.toNat_of_nonneg (by have := (le_max_right N₀ (k+2)).trans hN; omega)
  have hNM : N = (M : ℤ)+k+1 := by omega
  have hM : 1 ≤ M := by have := (le_max_right N₀ (k+2)).trans hN; omega
  refine ⟨k,M,top,hNM,hk,hM,fun n => hNM.symm ▸ hTop L.val hLp M n,?_ ,?_⟩
  · intro x hx
    apply hVac L.val ((le_max_left L₀ (1/s)).trans ((le_max_right (1 : ℝ) _).trans hL)) N
      ((le_max_left N₀ (k+2)).trans hN)
    rw [mem_ball_zero_iff, norm_mul]
    have hx' := mem_closedBall_zero_iff.mp hx
    exact ((mul_le_mul_of_nonneg_right hx' (norm_nonneg (g : ℂ))).trans_lt
      (mul_lt_mul_of_pos_left (hg.trans_le (min_le_left ..)) (by norm_num))).trans (by linarith)
  · have h := ((hMass G hG.le le_rfl s hw T hTp hLT).1 top M 0 (Nat.zero_le _)).2
    simp only [Nat.cast_zero, referenceUV_uvNormScale, referenceUV_sourceFugacity,
      referenceUV_fermionFugacity, mul_zero, neg_zero, zpow_zero, Real.sqrt_one,
      ENNReal.ofReal_one, one_mul, mul_one, one_div] at h
    refine le_trans ?_ h
    unfold referenceUV_uvJointMass
    refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
      ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl ?_
    unfold nativeUVC3TopSteinerInputMass
    split
    · rename_i hf
      apply mul_le_mul' le_rfl
      refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun β _ => lintegral_mono fun x => ?_
      letI : Nonempty (Fin f ⊕ Fin q) := ⟨.inl ⟨0, by omega⟩⟩
      unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      apply ENNReal.ofReal_le_ofReal
      gcongr
      exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
    · exact le_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
