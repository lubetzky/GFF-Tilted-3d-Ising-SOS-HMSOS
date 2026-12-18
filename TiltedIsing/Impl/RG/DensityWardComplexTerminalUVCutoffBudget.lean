-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTerminalUVCutoffBudget
import Mathlib.Tactic

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The cutoff carrier and its mass are independent of the coupling.
The complex vacuum guard holds on the same carrier, with the period
and UV cutoff thresholds chosen for the whole disc. -/
theorem packet8Ward_complexTerminalUVCutoffBudget_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K ⊆ Ioi 0)
    (d₀ ε : ℝ) (hd₀ : 0 < d₀) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ₀ d G Z C : ℝ, 0 < κ₀ ∧ 0 < d ∧ 0 < G ∧ 0 < Z ∧ 0 < C ∧
    ∀ κ : ℝ, κ ≤ κ₀ → ∀ (D : AdaptedInfraredCutoffData),
    let s := packet7InitialRadius D / 2
    let Q := packet7C3Parameters D
    ∀ (hw : s ∈ K), d₀ ≤ Q.discriminant →
    (∀ g ∈ ball (0 : ℂ) d, ‖g / (Q.discriminant : ℂ)‖ₑ ≤ ENNReal.ofReal G) ∧
    (∀ᶠ L : Ici (1 : ℝ) in atTop,
      let T := s*L.val
      let hs := hKpos hw
      let hT := mul_pos hs (zero_lt_one.trans_le L.property)
      haveI : Fact (0 < T) := ⟨hT⟩
      1 ≤ T ∧ ∀ᶠ N : ℤ in atTop, ∃ (k : ℤ) (M : ℕ) (top : NativeUVC3TopDilation),
        N = (M : ℤ)+k+1 ∧ (2 : ℝ)^k ≤ s ∧ 1 ≤ M ∧
        (∀ n, Q.uvCutoff L.val N n = nativeUVC3TopCutoff T top M n) ∧
        (∀ g ∈ ball (0 : ℂ) d, ∀ x ∈ closedBall (0 : ℂ) (3/2 : ℝ),
          scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile (packet7InitialRadius D)
            packet7Gaussian (x*g) L.val N) ≠ 0) ∧
        referenceUV_uvJointMass (ENNReal.ofReal G) (ENNReal.ofReal Z)
          (nativeUVC3TopSteinerInputMass T s hT hs top M 0 κ ε⁻¹) ≤ ENNReal.ofReal C) := by
  obtain ⟨κ₀, dReal, G, Z, C, hκ₀, hdReal, hG, hZ, hC, hMass⟩ :=
    packet8Ward_terminalUVCutoffBudget_on_compact K hK hKpos d₀ ε hd₀ hε hsmall
  obtain ⟨v, hv, hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc K hK hKpos d₀ hd₀
  let d := min (v/2) (d₀*G)
  refine ⟨κ₀, d, G, Z, C, hκ₀, lt_min (half_pos hv) (mul_pos hd₀ hG), hG, hZ, hC, ?_⟩
  intro κ hκ D s Q hw hDisc
  have hDiscPos : 0 < Q.discriminant := hd₀.trans_le hDisc
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [← ofReal_norm, norm_div, Complex.norm_of_nonneg hDiscPos.le]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ hDiscPos).mpr (((mem_ball_zero_iff.mp hg).le.trans (min_le_right ..)).trans
      ((mul_le_mul_of_nonneg_right hDisc hG.le).trans_eq (mul_comm _ _)))
  obtain ⟨L₀, N₀, hVac⟩ := hVac D hw hDisc
  have hCarrier := (hMass κ hκ D hw hDisc 0 (by simpa using hdReal)).2
  filter_upwards [hCarrier,
    eventually_ge_atTop (⟨max 1 L₀, le_max_left ..⟩ : Ici (1 : ℝ))] with L hCarrier hL
  refine ⟨hCarrier.1, ?_⟩
  filter_upwards [hCarrier.2, eventually_ge_atTop N₀] with N hCarrier hN
  obtain ⟨k, M, top, hEq, hk, hM, hTop, _, hMass⟩ := hCarrier
  refine ⟨k, M, top, hEq, hk, hM, hTop, ?_, hMass⟩
  intro g hg x hx
  apply hVac L.val ((le_max_right (1 : ℝ) L₀).trans hL) N hN
  rw [mem_ball_zero_iff, norm_mul]
  have hprod := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg g)
  have hg' := (mem_ball_zero_iff.mp hg).trans_le (min_le_left ..)
  exact (hprod.trans_lt (mul_lt_mul_of_pos_left hg' (by norm_num))).trans (by linarith)

end TiltedIsing.Impl.RG.Weak51.WardMerger
