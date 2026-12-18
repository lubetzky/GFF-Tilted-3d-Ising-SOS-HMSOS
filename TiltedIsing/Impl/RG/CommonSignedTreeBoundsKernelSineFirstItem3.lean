-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineEndpointSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineRemainderSeries

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Item 3 at the actual first sine shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The sine chart satisfies all seven item 3 clauses at shell zero,
with both absolute masses seeded by the physical endpoint. The initial
spatial reserve also controls the signed readout and fixed trim. -/
theorem KernelChart.sineFirst_item3At_of_endpoint (D : KernelChart) (hD : D.loc = .sine)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ ≤ κ₀ →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ, mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
          ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
            (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
            conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
            ∀ h : ℕ → JetFlowLocalVector × ℂ, (h 0).2 = 0 →
              let H : Hist 0 := fun i => h i.val
              JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
              D.item3At W hp h κ b ε.val δ C 0 := by
  obtain ⟨κ₀, hκ₀, hFirst⟩ := D.sineFirst_remainderMass_of_endpoint hD A hS hSh
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκcap b c₁ cΓ hb hres θ
  obtain ⟨ε₀, C, hε₀, hC, hFirst⟩ := hFirst κ hκ hκcap b c₁ cΓ hb hres
  obtain ⟨L, hL, hread⟩ := jetLocalReadout_norm_bound θ.val θ.property
  let M := L * b⁻¹ ^ 2
  let a := memory (3 / 4) 1 0
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : a ≤ 1 := by
    unfold a memory
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    norm_num
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let T := ((1 + M) * C) / a
  have hT : 0 < T := div_pos (mul_pos (by linarith) hC) ha
  have hC' : C ≤ T * a := by
    dsimp only [T]
    rw [div_mul_cancel₀ _ ha.ne']
    nlinarith [mul_nonneg hM hC.le]
  have hMC : M * C ≤ T * a := by
    dsimp only [T]
    rw [div_mul_cancel₀ _ ha.ne']
    nlinarith
  have hTa : T * a ≤ T := mul_le_of_le_one_right hT.le ha₁
  refine ⟨ε₀, T, hε₀, hT, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P
  obtain ⟨hsum, hraw, htrim, htag⟩ := hFirst ε hε W hp δ hδ hδε hW h hz P
  let V : JetKernel D.p := hp ▸ W.toJetKernel
  let O := D.rootOut V h 0
  let s := infraredScale D.shell 1
  let B := D.step H V
  let S (i : O.Ix) := jetFlowLocalEncode ((O.term i).localReadout s)
  change JetKernel.tsum O.term = B at hsum
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hrawFin : (∑' i, (O.term i).normAt θ.val b s) < ⊤ := hraw.trans_lt ENNReal.ofReal_lt_top
  have htrimFin : (∑' i, (D.rem 1 (O.term i)).normAt κ b s) < ⊤ :=
    htrim.trans_lt ENNReal.ofReal_lt_top
  have hv : @JetSamplingKernel.Valid D.sampler D.shell 1 := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid A 1
  have hTrimSum : JetKernel.tsum (fun i => D.rem 1 (O.term i)) = D.rem 1 B :=
    (D.sineRem_tsum_of_sum_normAt_lt_top hD O.term 1 θ.val b θ.property hb hv hrawFin).trans
      (congrArg (D.rem 1) hsum)
  have hReadMass : (∑' i, ENNReal.ofReal ‖S i‖) ≤ ENNReal.ofReal ((M * C) * δ) := by
    calc
      _ ≤ ∑' i, ENNReal.ofReal M * (O.term i).normAt θ.val b s := by
        apply ENNReal.tsum_le_tsum
        intro i
        refine (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le _)).trans ?_
        exact hread D.p (O.term i) b s hb hs ((ENNReal.le_tsum i).trans_lt hrawFin)
      _ ≤ ENNReal.ofReal (M * (C * δ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hM]
        exact mul_le_mul_right hraw _
      _ = _ := congrArg ENNReal.ofReal (by dsimp only [M]; ring)
  change (∀ n l x, HasSum (fun i => (O.term i).value n l x) (B.value n l x)) ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n l x
    rw [← hsum]
    exact (jetKernelTree_coefficient_summable_all O.term θ.val b s hbpos hs hrawFin n l x).hasSum
  · intro n l x
    change HasSum (fun i => (D.rem 1 (O.term i)).value n l x) ((D.rem 1 B).value n l x)
    rw [← hTrimSum]
    exact (jetKernelTree_coefficient_summable_all (fun i => D.rem 1 (O.term i))
      κ b s hbpos hs htrimFin n l x).hasSum
  · let Q : JetKernelTreeNormParameters := ⟨θ.val, b, s, hbpos, hs⟩
    let u (i : O.Ix) : JetKernelTreeFullSpace D.p Q :=
      ⟨O.term i, (ENNReal.le_tsum i).trans_lt hrawFin⟩
    have hu : Summable (fun i => ‖u i‖) := ENNReal.summable_toReal hrawFin.ne
    obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q θ.property hb
    change HasSum S (jetFlowLocalEncode (B.localReadout s))
    rw [← hsum]
    simpa only [hF, jetKernelTreeFullSpace_tsum_val Q u hu] using F.hasSum hu.of_norm.hasSum
  · exact hReadMass.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (hMC.trans hTa) hδ).trans (mul_le_mul_of_nonneg_left hδε hT.le)))
  · refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans
      (hReadMass.trans (ENNReal.ofReal_le_ofReal ?_))
    calc
      _ ≤ (T * a) * δ := mul_le_mul_of_nonneg_right hMC hδ
      _ = _ := by change (T * a) * δ = T * δ * a; ring
  · exact htrim.trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_right (hC'.trans hTa) hδ).trans (mul_le_mul_of_nonneg_left hδε hT.le)))
  · refine htag.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (T * a) * δ := mul_le_mul_of_nonneg_right hC' hδ
      _ = _ := by change (T * a) * δ = T * δ * a; ring

end TiltedIsing.Impl.RG.Packet3
