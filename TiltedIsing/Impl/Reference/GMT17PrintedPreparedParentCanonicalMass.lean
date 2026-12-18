-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerItem3Prefix
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineItem3
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import Mathlib.Tactic

/-! # Raw canonical root mass on positive prescribed shells -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The joined prefix estimate also supplies the raw mass of the actual
canonical endpoint at positive depth. The spatial and degree reserves are
chosen before the prescribed ratios and the prefix length. -/
theorem KernelChart.sineRootOut_positiveMass_of_trim_bound
    (D : KernelChart) (hD : D.loc = .sine)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hTrim : ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ K : JetKernel D.p,
        let θ := Real.sqrt 2 * κ
        let s := infraredScale D.shell 1
        K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s)
    (hValid : ∀ k, @JetSamplingKernel.Valid D.sampler D.shell k)
    (c₁ cΓ M : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) :
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ : ℝ),
      κ.val ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
      ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
          (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
          conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
          ∀ (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ), (h 0).2 = 0 →
          JetKernelTreeShellControl (D.pair (j := 0) (fun i => h i.val))
            θ.val (infraredScale D.shell 0) c₁ cΓ →
          (∀ j < J,
            let H : Hist (j + 1) := fun i => h i.val
            Nonempty (SineBranchShellControl (D.oldUnitPair H) κ.val
              (infraredScale D.shell (j + 1)) c₁ cΓ M) ∧
            (∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε.val) ∧
            (∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε.val) ∧
            ‖(h (j + 1)).1.2.2‖ ≤ ε.val ∧ ‖(h (j + 1)).2‖ ≤ ε.val) →
          ∀ j < J,
            let V : JetKernel D.p := hp ▸ W.toJetKernel
            let O := D.rootOut V h (j + 1)
            (∑' i, (O.term i).normAt κ.val b (infraredScale D.shell (j + 2))) < ⊤ := by
  obtain ⟨cap, hcap, hread⟩ := D.sineRootInput_readoutMass_of_splitBudget hD
  obtain ⟨κ, b, E, C, B, hκ, hb, hE, hC, hB, hE96, hsmall, hreserve, hdepth⟩ :=
    D.sineRemainder_uniformJoined_with_reserves_of_trim_bound hD (min κ₀ cap)
      (lt_min hκ₀ hcap) hTrim hValid c₁ cΓ M hc₁ hcΓ hM
  obtain ⟨_, _, hread⟩ :=
    hread κ.val κ.property (hκ.trans (min_le_right _ _)) b c₁ cΓ hb hc₁ hcΓ
  refine ⟨κ, b, E, hκ.trans (min_le_left _ _), hb, hE, hE96, ?_⟩
  intro θ ε hε W hp δ hδ hδε hW h J hz₀ P₀ hdata j hj
  let V : JetKernel D.p := hp ▸ W.toJetKernel
  let H : Hist (j + 1) := fun i => h i.val
  let R := (D.rootOut V h j).map (D.rem (j + 1))
  let s := infraredScale D.shell (j + 1)
  let c := (h (j + 1)).1
  let x := B * ε.val
  let m := C * δ * memory (3 / 4) (j + 1) 0
  let P := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  have hεpos : 0 ≤ ε.val := hδ.trans hδε
  have hε96 : ε.val ≤ 1 / 96 := hε.trans hE96
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hCx : C ≤ B := by rw [hB]; exact le_add_of_nonneg_right hP
  have hBpos : 0 ≤ B := hC.le.trans hCx
  have hx : 0 ≤ x := mul_nonneg hBpos hεpos
  have hm : 0 ≤ m := mul_nonneg (mul_nonneg hC.le hδ) (Real.rpow_nonneg (by norm_num) _)
  have hsmallx : (c₁ / cΓ) * x ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε hBpos)
      (div_nonneg hc₁.le hcΓ.le)).trans hsmall
  obtain ⟨hR, hR₀⟩ := hdepth ε hε W hp δ hδ hδε hW h J hz₀ P₀ hdata j hj.le
  obtain ⟨⟨S⟩, hν, hv, hq, hz⟩ := hdata j hj
  have hI (i : R.Ix) : (R.term i).IsIrrelevant := D.rem_isIrrelevant _ _
  have hRpoint (i : R.Ix) : wickJoinedNormAt (R.term i) κ.val b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hR.trans_lt ENNReal.ofReal_lt_top)
  have hcost := sineLocalCost_le D b hb c (h (j + 1)).2 ε.val
    (hε96.trans (by norm_num)) hν hv hq hz
  have hcost' : M * D.oldUnitWeightedLocalCost b c (h (j + 1)).2 ≤ P * ε.val :=
    (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hM)).trans_eq (mul_assoc _ _ _).symm
  have hactivity := D.sineInputActivity_sum_le_of_joined H R κ.val b S.radius M
    (zero_lt_one.trans_le hb) S.radius_nonneg hM S.radius_le hRpoint
  have hAct : (∑' i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix,
        ∑ u : sineAddressComponents i, D.sineInputActivity H R i u κ.val b s S.radius) ≤
        ENNReal.ofReal x := by
    refine (hactivity.trans (add_le_add hR (ENNReal.ofReal_le_ofReal hcost'))).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hC.le hεpos) (mul_nonneg hP hεpos)]
    congr 1
    rw [show x = (C + P) * ε.val from congrArg (fun y : ℝ => y * ε.val) hB, add_mul]
  have hRx : (∑' i, wickJoinedNormAt (R.term i) κ.val b s) ≤ ENNReal.ofReal x :=
    hR.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCx hεpos))
  have hζ : ‖(1 : ℂ) + KernelChart.z H - 1‖ ≤ 1 / 96 := by
    rw [add_sub_cancel_left]
    exact hz.trans hε96
  exact (hread H R M S (hValid (j + 2)) ε.val x m hεpos hx hm hsmallx
    (hz.trans hε96) hz hν hv hq (hreserve _ hζ) hI hRx hR₀ hAct).1

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- For the calibrated checkerboard chart, its actual positive shell
lines discharge the primitive inner-shell premise of the raw root estimate. -/
theorem chartCellRootOut_positiveMass_of_topControl (D : InfraredShellData) :
    let A := chartTwoStartUnitCandidate D
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ c₁ cΓ : ℝ), 1 ≤ b ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧
      0 < c₁ ∧ 0 < cΓ ∧
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
      ∀ ε : ConditionalRGDegreeParameter, ε.val ≤ ε₀ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = A.p)
          (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
          conditionalRGInfraredEndpointNorm ε D.dStar θ W.kernel ≤ ENNReal.ofReal δ →
          ∀ (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ), (h 0).2 = 0 →
          JetKernelTreeShellControl (A.pair (j := 0) (fun i => h i.val))
            θ.val (infraredScale D 0) c₁ cΓ →
          (∀ j ≤ J, 1 ≤ j →
            (∀ ω, ‖(h j).1.1 ω‖ ≤ ε.val) ∧ (∀ ω k, ‖(h j).1.2.1 ω k‖ ≤ ε.val) ∧
            ‖(h j).1.2.2‖ ≤ ε.val ∧ ‖(h j).2‖ ≤ ε.val) →
          ∀ j < J,
            let V : JetKernel A.p := hp ▸ W.toJetKernel
            let O := A.rootOut V h (j + 1)
            (∑' i, (O.term i).normAt κ.val b (infraredScale D (j + 2))) < ⊤ := by
  intro A
  obtain ⟨c₁, cΓ, κ₀, hc₁, hcΓ, hκ₀, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  have hM : 1 ≤ chartInnerLineRadius D := le_max_left _ _
  obtain ⟨κ, b, ε₀, hκ, hb, hε₀, hε96, hMass⟩ :=
    A.sineRootOut_positiveMass_of_trim_bound rfl κ₀ hκ₀
      (chartCellSineRem_first_normAt_le D) (chartCellSampler_valid D)
      c₁ cΓ (chartInnerLineRadius D) hc₁ hcΓ hM
  refine ⟨κ, b, ε₀, c₁, cΓ, hb, hε₀, hε96, hc₁, hcΓ, ?_⟩
  intro θ ε hε W hp δ hδ hδε hW h J hz P hdata
  refine hMass ε hε W hp δ hδ hδε hW h J hz P ?_
  intro j hj
  obtain ⟨hν, hv, hQuartic, hr⟩ := hdata (j + 1) (Nat.succ_le_of_lt hj) (Nat.succ_pos j)
  have hlast : KernelChart.z (fun i : Fin (j + 2) => h i.val) = (h (j + 1)).2 := rfl
  exact ⟨hShell κ.property.le hκ (Nat.succ_pos j) (fun i => h i.val)
    (hlast ▸ hr.trans (hε.trans (hε96.trans (by norm_num)))), hν, hv, hQuartic, hr⟩

end TiltedIsing.Impl.Reference.GMT17Native
