-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerItem3Seed
public import TiltedIsing.Impl.Reference.GMT17NativeChartCellItem3
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineItem3
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # The checkerboard sampler in the all-depth prefix estimate

The common joined recurrence uses the sampler's validity at each
outgoing scale. Its seed uses the actual chart trim estimate proved
at the first outgoing scale.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The joined sine remainder prefix follows from the fixed-scale
trim bound at the first outgoing scale and validity at every scale. -/
theorem KernelChart.sineRemainder_uniformJoined_with_reserves_of_trim_bound
    (D : KernelChart) (hD : D.loc = .sine)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hTrim : ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ K : JetKernel D.p,
        let θ := Real.sqrt 2 * κ
        let s := infraredScale D.shell 1
        K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s)
    (hValid : ∀ k, @JetSamplingKernel.Valid D.sampler D.shell k) (c₁ cΓ M : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) :
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ C B : ℝ), κ.val ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ 0 < C ∧
      B = C + M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) ∧
      ε₀ ≤ 1 / 96 ∧ (c₁ / cΓ) * (B * ε₀) ≤ 1 ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1) ∧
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
          ∀ j ≤ J,
            let V : JetKernel D.p := hp ▸ W.toJetKernel
            let R := (D.rootOut V h j).map (D.rem (j + 1))
            let t := infraredScale D.shell (j + 1)
            (∑' i, wickJoinedNormAt (R.term i) κ.val b t) ≤ ENNReal.ofReal (C * ε.val) ∧
            (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ.val b t) ≤
              ENNReal.ofReal (C * δ * memory (3 / 4) (j + 1) 0) := by
  obtain ⟨cap₁, hc₁', hseed⟩ := D.sineFirst_joinedRemainderMass_of_trim_bound hD hTrim
  obtain ⟨cap₂, hc₂', hstep⟩ := D.sineRemainder_step_joinedMass_of_splitBudget hD
  let κ : {x : ℝ // 0 < x} := ⟨min κ₀ (min cap₁ cap₂), lt_min hκ₀ (lt_min hc₁' hc₂')⟩
  have hκ₁ : κ.val ≤ cap₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₂ : κ.val ≤ cap₂ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ct, Cs, hCt, hCs, hstep⟩ := hstep κ.val κ.property hκ₂
  have hJs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  obtain ⟨b, hb, hgram, hself⟩ :=
    jetFlow_choose_degree (Cs / (4 * jetKernelOneStepSelfConstant)) cΓ
  have hself' : Cs * (Real.sqrt cΓ / b) ^ 2 ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 := by
    convert hself using 1
    field_simp
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve ζ hz
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith
  have hseedReserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := hreserve 1 (by norm_num)
    simpa only [norm_one, mul_one, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      using h
  obtain ⟨εSeed, Cseed, hεSeed, hCseed, hseed⟩ :=
    hseed κ.val κ.property hκ₁ b c₁ cΓ hb hseedReserve
  let P := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
  let R := max Cseed P
  let B := R + P
  let a := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let d := jetFlowDecay
  let L := Cs * (Real.sqrt cΓ / b) ^ 2
  let ratio := c₁ / cΓ
  let T := Ct * ratio
  have hP : 0 < P := by dsimp only [P]; positivity
  have hR : 0 < R := hCseed.trans_le (le_max_left _ _)
  have hB : 0 < B := add_pos hR hP
  have hBR : B ≤ 2 * R := by have := le_max_right Cseed P; dsimp only [B]; linarith
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hd : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  have hd₁ : d < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hgap : 0 < d - a := sub_pos.mpr jetSharp_rate_gap
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLam : 0 < ratio := div_pos hc₁ hcΓ
  have hT : 0 < T := mul_pos hCt hLam
  let ℓ : ℝ := 1 / 192
  let εnorm := 1 - (2 : ℝ) ^ (-(2 * ℓ))
  have hεnorm : 0 < εnorm :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num [ℓ]))
  let E := min εSeed (min (1 / 96) (min εnorm (min (1 / (ratio * B))
    (min (((1 - d) * R) / (T * B ^ 2)) (((d - a) / 2) / (T * B))))))
  have hE : 0 < E := lt_min hεSeed (lt_min (by norm_num) (lt_min hεnorm
    (lt_min (by positivity)
      (lt_min (div_pos (mul_pos (sub_pos.mpr hd₁) hR) (by positivity))
        (div_pos (half_pos hgap) (by positivity))))))
  have hEsmall : ratio * (B * E) ≤ 1 := by
    have he : E ≤ 1 / (ratio * B) :=
      ((((min_le_right _ _).trans (min_le_right _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _))
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hLam hB)).mp he
  refine ⟨κ, b, E, R, B, min_le_left _ _, hb, hE, hR, rfl,
    (min_le_right _ _).trans (min_le_left _ _), hEsmall, hreserve, ?_⟩
  intro θ ε hε W hp δ hδ hδε hW h J hz₀ P₀ hdata
  let v : JetKernel D.p := hp ▸ W.toJetKernel
  let K j := (D.rootOut v h j).map (D.rem (j + 1))
  let Y j := ∑' i, wickJoinedNormAt ((K j).term i) κ.val b (infraredScale D.shell (j + 1))
  let Z j := ∑' i : {i : (K j).Ix // (K j).initialR i = true},
    wickJoinedNormAt ((K j).term i.val) κ.val b (infraredScale D.shell (j + 1))
  let m j := Cseed * δ * memory (3 / 4) 1 0 * d ^ j
  have hε₀ : 0 ≤ ε.val := hδ.trans hδε
  have hε₉₆ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεrest := ((hε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hsmall : ratio * (B * ε.val) ≤ 1 := by
    have he := hεrest.trans (min_le_left _ _)
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (mul_pos hLam hB)).mp he
  have hforce : T * B ^ 2 * ε.val ≤ (1 - d) * R := by
    have he := (hεrest.trans (min_le_right _ _)).trans (min_le_left _ _)
    exact mul_comm ε.val _ ▸ (le_div_iff₀ (by positivity : 0 < T * B ^ 2)).mp he
  have htag : T * (B * ε.val) ≤ (d - a) / 2 := by
    have he := (hεrest.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (mul_pos hT hB)).mp he
    nlinarith only [hh]
  have hbase := hseed ε (hε.trans (min_le_left _ _)) W hp δ hδ hδε hW h hz₀ P₀
  have hrec (j : ℕ) (hj : j ≤ J) :
      Y j ≤ ENNReal.ofReal (R * ε.val) ∧ Z j ≤ ENNReal.ofReal (m j) := by
    induction j with
    | zero =>
      refine ⟨hbase.1.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
      · exact mul_le_mul (le_max_left _ _) hδε hδ hR.le
      · simpa only [m, pow_zero, mul_one] using hbase.2
    | succ j ih =>
      have hj' : j < J := by omega
      obtain ⟨hY, hZ⟩ := ih hj'.le
      obtain ⟨⟨S⟩, hν, hv, hLam', hz⟩ := hdata j hj'
      let H : Hist (j + 1) := fun i => h i.val
      let s := infraredScale D.shell (j + 1)
      let c := (h (j + 1)).1
      let z := (h (j + 1)).2
      have hcost := sineLocalCost_le D b hb c z ε.val (hε₉₆.trans (by norm_num)) hν hv hLam' hz
      have hcostM : M * D.oldUnitWeightedLocalCost b c z ≤ P * ε.val := by
        exact (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hM)).trans_eq (mul_assoc _ _ _).symm
      have hK i : wickJoinedNormAt ((K j).term i) κ.val b s < ⊤ :=
        (ENNReal.le_tsum i).trans_lt (hY.trans_lt ENNReal.ofReal_lt_top)
      have hA := D.sineInputActivity_sum_le_of_joined H (K j) κ.val b S.radius M
        (zero_lt_one.trans_le hb) S.radius_nonneg hM S.radius_le hK
      have hinput := hA.trans (add_le_add hY (ENNReal.ofReal_le_ofReal hcostM))
      have hx : 0 ≤ B * ε.val := mul_nonneg hB.le hε₀
      have hinput' : (∑' i : Unit ⊕ Unit ⊕ Unit ⊕ (K j).Ix,
          ∑ u : sineAddressComponents i, D.sineInputActivity H (K j) i u κ.val b s S.radius) ≤
          ENNReal.ofReal (B * ε.val) := by
        refine hinput.trans_eq ?_
        rw [← ENNReal.ofReal_add (mul_nonneg hR.le hε₀) (mul_nonneg hP.le hε₀)]
        congr 1
        exact (add_mul _ _ _).symm
      have hm : 0 ≤ m j := by
        dsimp only [m]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCseed.le hδ) (Real.rpow_nonneg (by norm_num) _))
          (pow_nonneg hd _)
      have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 2) := hValid (j + 2)
      have hI (i : (K j).Ix) : ((K j).term i).IsIrrelevant := D.rem_isIrrelevant _ _
      have hζ : ‖1 + KernelChart.z H - 1‖ ≤ 1 / 96 := by
        rw [add_sub_cancel_left]
        exact hz.trans hε₉₆
      obtain ⟨ho, ho₀⟩ := hstep H (K j) hvalid S.shell S.displacement S.radius_nonneg rfl hb
        hK S.lines (hz.trans hε₉₆) hI (hreserve _ hζ) (B * ε.val) (m j)
        hx hm hsmall hinput' hZ
      have hq₁ : b ^ 4 * ‖(1 + z) ^ 2 * c.2.2‖ ≤ P * ε.val := by
        have hq₀ : b ^ 4 * ‖(1 + z) ^ 2 * c.2.2‖ ≤ D.oldUnitWeightedLocalCost b c z := by
          unfold KernelChart.oldUnitWeightedLocalCost
          exact le_add_of_nonneg_left (add_nonneg
            (mul_nonneg (sq_nonneg b) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
            (mul_nonneg (sq_nonneg b) (Finset.sum_nonneg (fun _ _ =>
              add_nonneg (norm_nonneg _) (norm_nonneg _)))))
        have hqNN : 0 ≤ b ^ 4 * ‖(1 + z) ^ 2 * c.2.2‖ :=
          mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) (norm_nonneg _)
        exact (hq₀.trans (le_mul_of_one_le_left (hqNN.trans hq₀) hM)).trans hcostM
      have hlin : a * R + L * B ≤ d * R := by
        have h := mul_le_mul_of_nonneg_left hBR hL
        have h' := mul_le_mul_of_nonneg_right hself' hR.le
        dsimp only [L, d, a] at h ⊢
        nlinarith only [h, h']
      have hO := ho.trans (add_le_add (add_le_add (mul_le_mul_right hY _)
        (mul_le_mul_right (add_le_add hY (ENNReal.ofReal_le_ofReal hq₁)) _)) le_rfl)
      have hO₀ := ho₀
      refine ⟨hO.trans ?_, hO₀.trans ?_⟩
      · change ENNReal.ofReal a * ENNReal.ofReal (R * ε.val) +
          ENNReal.ofReal L * (ENNReal.ofReal (R * ε.val) + ENNReal.ofReal (P * ε.val)) +
          ENNReal.ofReal (T * (B * ε.val) ^ 2) ≤ _
        rw [← ENNReal.ofReal_add (mul_nonneg hR.le hε₀) (mul_nonneg hP.le hε₀),
          ← add_mul, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hL,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        change a * (R * ε.val) + L * (B * ε.val) + T * (B * ε.val) ^ 2 ≤ R * ε.val
        nlinarith only [mul_le_mul_of_nonneg_right hlin hε₀, mul_le_mul_of_nonneg_right hforce hε₀]
      · change (ENNReal.ofReal a + ENNReal.ofReal L) * ENNReal.ofReal (m j) +
          ENNReal.ofReal (T * (B * ε.val) * m j) ≤ ENNReal.ofReal (m (j + 1))
        rw [← ENNReal.ofReal_add ha hL, ← ENNReal.ofReal_mul (add_nonneg ha hL),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hh : a + L + T * (B * ε.val) ≤ d := by
          dsimp only [a, L, d] at *
          linarith only [hself', htag]
        have h := mul_le_mul_of_nonneg_right hh hm
        dsimp only [m] at h ⊢
        rw [pow_succ]
        nlinarith only [h]
  intro j hj
  obtain ⟨hY, hZ⟩ := hrec j hj
  refine ⟨hY, hZ.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  unfold m
  calc
    _ ≤ Cseed * δ * memory (3 / 4) (j + 1) 0 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sine_memory_succ_le j) (mul_nonneg hCseed.le hδ)
    _ ≤ R * δ * memory (3 / 4) (j + 1) 0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
        (Real.rpow_nonneg (by norm_num) _)

/-- Item 3 at every shell of an admissible prescribed sine history.
The endpoint and shell-zero controls use the stronger rate `√2 * κ`.
At positive depths `SineBranchShellControl` uses line rate `η = 2^{1/4} * κ`
and a displacement radius `0 ≤ R ≤ M * s` on the same Gram realization.
For a pair of jet legs of orders `d_l, d_m`, the weighted ℓ¹ line sum is
at most `(c₁ / s) * s^{d_l + d_m} * R^m`, where `m = 0, 1, 2` counts
displaced endpoints. The control contains no premise on contracted trees
or recursive roots. The positive budget keeps the old local and
kinetic-subtraction leaves separate. Both the actual fixed remainders and
the dimensionless readouts retain the initial-tagged short-memory bound. -/
theorem KernelChart.sineItem3At_of_trim_bound_with_rate_cap
    (D : KernelChart) (hD : D.loc = .sine)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (hTrim : ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧ ∀ K : JetKernel D.p,
        let θ := Real.sqrt 2 * κ
        let s := infraredScale D.shell 1
        K.FiniteAt θ b s → (D.rem 1 K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s)
    (hValid : ∀ k, @JetSamplingKernel.Valid D.sampler D.shell k) (c₁ cΓ M : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) :
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ C : ℝ), κ.val ≤ κ₀ ∧ 1 ≤ b ∧ 0 < ε₀ ∧ 0 < C ∧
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
          ∀ j ≤ J, D.item3At W hp h κ.val b ε.val δ C j := by
  obtain ⟨cap₀, hcap₀, hfirst⟩ := D.sineFirst_item3At_of_trim_bound hD hTrim (hValid 1)
  obtain ⟨cap₁, hcap₁, hread⟩ := D.sineRootInput_readoutMass_of_splitBudget hD
  obtain ⟨κ, b, E, C, B, hκcap, hb, hE, hC, hB, hE96, hEsmall, hreserve, hdepth⟩ :=
    D.sineRemainder_uniformJoined_with_reserves_of_trim_bound hD (min κ₀ (min cap₀ cap₁))
      (lt_min hκ₀ (lt_min hcap₀ hcap₁)) hTrim hValid c₁ cΓ M hc₁ hcΓ hM
  have hcap₀' := (hκcap.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcap₁' := (hκcap.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hseedReserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hh := hreserve 1 (by norm_num)
    simpa only [norm_one, mul_one, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
      using hh
  obtain ⟨E₀, C₀, hE₀, hC₀, hfirst⟩ :=
    hfirst κ.val κ.property hcap₀' b c₁ cΓ hb hseedReserve
  obtain ⟨L, hL, hread⟩ := hread κ.val κ.property hcap₁' b c₁ cΓ hb hc₁ hcΓ
  have hBpos : 0 < B := by rw [hB]; positivity
  let T := C₀ + C + L * (1 + B) + 2 * L * C
  have hT : 0 < T := by dsimp only [T]; positivity
  have hCT : C ≤ T := by dsimp only [T]; nlinarith [mul_nonneg hL.le hBpos.le, mul_nonneg hL.le hC.le]
  have hC₀T : C₀ ≤ T := by dsimp only [T]; nlinarith [mul_nonneg hL.le hBpos.le, mul_nonneg hL.le hC.le]
  have hLT : L * (1 + B) ≤ T := by dsimp only [T]; nlinarith [mul_nonneg hL.le hC.le]
  have hLCT : 2 * L * C ≤ T := by dsimp only [T]; nlinarith [mul_nonneg hL.le hBpos.le]
  refine ⟨κ, b, min E E₀, T, hκcap.trans (min_le_left _ _), hb, lt_min hE hE₀, hT, ?_⟩
  intro θ ε hε W hp δ hδ hδε hW h J hz₀ P₀ hdata
  let V : JetKernel D.p := hp ▸ W.toJetKernel
  have hεp : 0 ≤ ε.val := hδ.trans hδε
  have hεE := hε.trans (min_le_left _ _)
  have hε₉₆ := hεE.trans hE96
  have hsmall : (c₁ / cΓ) * (B * ε.val) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hεE hBpos.le)
      (div_nonneg hc₁.le hcΓ.le)).trans hEsmall
  have hdepth := hdepth ε hεE W hp δ hδ hδε hW h J hz₀ P₀ hdata
  have hnorm (j : ℕ) (hj : j ≤ J) :
      let O := D.rootOut V h j
      let t := infraredScale D.shell (j + 1)
      (∑' i, (D.rem (j + 1) (O.term i)).normAt κ.val b t) ≤ ENNReal.ofReal (C * ε.val) ∧
      (∑' i : {i : O.Ix // O.initialR i = true},
        (D.rem (j + 1) (O.term i.val)).normAt κ.val b t) ≤
        ENNReal.ofReal (C * δ * memory (3 / 4) (j + 1) 0) := by
    intro O t
    obtain ⟨hfull, htag⟩ := hdepth j hj
    have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
    exact ⟨(ENNReal.tsum_le_tsum (fun i =>
      wickNormAt_le_joinedNormAt _ _ _ _ κ.property.le ht)).trans hfull,
      (ENNReal.tsum_le_tsum (fun i =>
        wickNormAt_le_joinedNormAt _ _ _ _ κ.property.le ht)).trans htag⟩
  intro j hj
  induction j with
  | zero =>
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ :=
      hfirst ε (hε.trans (min_le_right _ _)) W hp δ hδ hδε hW h hz₀ P₀
    have hmass : ENNReal.ofReal (C₀ * ε.val) ≤ ENNReal.ofReal (T * ε.val) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₀T hεp)
    have hmem : ENNReal.ofReal (C₀ * δ * memory (3 / 4) 1 0) ≤
        ENNReal.ofReal (T * δ * memory (3 / 4) 1 0) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀T hδ) (Real.rpow_nonneg (by norm_num) _))
    exact ⟨a₁, a₂, a₃, a₄.trans hmass, a₅.trans hmem, a₆.trans hmass, a₇.trans hmem⟩
  | succ j ih =>
    have hj' : j < J := by omega
    obtain ⟨⟨S⟩, hν, hv, hQuartic, hz⟩ := hdata j hj'
    let H : Hist (j + 1) := fun i => h i.val
    let R := (D.rootOut V h j).map (D.rem (j + 1))
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let c := (h (j + 1)).1
    let z := (h (j + 1)).2
    let x := B * ε.val
    let m := C * δ * memory (3 / 4) (j + 1) 0
    have hm : 0 ≤ m := mul_nonneg (mul_nonneg hC.le hδ) (Real.rpow_nonneg (by norm_num) _)
    have hx : 0 ≤ x := mul_nonneg hBpos.le hεp
    have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 2) := hValid (j + 2)
    have hI (i : R.Ix) : (R.term i).IsIrrelevant := D.rem_isIrrelevant _ _
    obtain ⟨hR, hR₀⟩ := hdepth j hj'.le
    have hRfin : (∑' i, wickJoinedNormAt (R.term i) κ.val b s) < ⊤ :=
      hR.trans_lt ENNReal.ofReal_lt_top
    have hRpoint i : wickJoinedNormAt (R.term i) κ.val b s < ⊤ :=
      (ENNReal.le_tsum i).trans_lt hRfin
    have hcost := sineLocalCost_le D b hb c z ε.val (hε₉₆.trans (by norm_num)) hν hv hQuartic hz
    let P := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖))
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hcost' : M * D.oldUnitWeightedLocalCost b c z ≤ P * ε.val :=
      (mul_le_mul_of_nonneg_left hcost (zero_le_one.trans hM)).trans_eq (mul_assoc _ _ _).symm
    have hactivity := D.sineInputActivity_sum_le_of_joined H R κ.val b S.radius M
      (zero_lt_one.trans_le hb) S.radius_nonneg hM S.radius_le hRpoint
    have hAct : (∑' i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix,
          ∑ u : sineAddressComponents i, D.sineInputActivity H R i u κ.val b s S.radius) ≤
          ENNReal.ofReal x := by
      refine (hactivity.trans (add_le_add hR (ENNReal.ofReal_le_ofReal hcost'))).trans_eq ?_
      rw [← ENNReal.ofReal_add (mul_nonneg hC.le hεp) (mul_nonneg hP hεp)]
      congr 1
      rw [show x = (C + P) * ε.val from congrArg (fun y : ℝ => y * ε.val) hB, add_mul]
    have hRx : (∑' i, wickJoinedNormAt (R.term i) κ.val b s) ≤ ENNReal.ofReal x :=
      hR.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (show C ≤ B by rw [hB]; exact le_add_of_nonneg_right hP) hεp))
    have hζ : ‖(1 : ℂ) + KernelChart.z H - 1‖ ≤ 1 / 96 := by
      rw [add_sub_cancel_left]
      exact hz.trans hε₉₆
    obtain ⟨hO, hreadAll, hread₀⟩ := hread H R M S hvalid ε.val x m hεp hx hm hsmall
      (hz.trans hε₉₆) hz hν hv hQuartic (hreserve _ hζ) hI hRx hR₀ hAct
    have hU := D.sineRootInput_rawMass_finite hD H R κ.property.le (zero_lt_one.trans_le hb)
      (hz.trans hε₉₆) hRfin
    obtain ⟨hrem, hrem₀⟩ := hnorm (j + 1) hj
    have hprev := (ih hj'.le).2.1
    obtain ⟨hsum, hsumRem, hsumRead⟩ := D.sineRootOut_series_succ_of_finiteMass
      hD V h j κ.property hb S.shell (hz.trans hε₉₆) hvalid hprev hU hO
      (hrem.trans_lt ENNReal.ofReal_lt_top)
    have hmem : 0 ≤ memory (3 / 4) (j + 2) 0 := Real.rpow_nonneg (by norm_num) _
    refine ⟨hsum, hsumRem, hsumRead, hreadAll.trans (ENNReal.ofReal_le_ofReal ?_),
      hread₀.trans (ENNReal.ofReal_le_ofReal ?_), hrem.trans (ENNReal.ofReal_le_ofReal ?_),
      hrem₀.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · calc
        L * (ε.val + x) = (L * (1 + B)) * ε.val := by dsimp only [x]; ring
        _ ≤ T * ε.val := mul_le_mul_of_nonneg_right hLT hεp
    · calc
        L * m ≤ (L * (C * δ)) * (2 * memory (3 / 4) (j + 2) 0) := by
          dsimp only [m]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (sine_memory_previous_le j) (by positivity)
        _ = (2 * L * C) * δ * memory (3 / 4) (j + 2) 0 := by ring
        _ ≤ T * δ * memory (3 / 4) (j + 2) 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLCT hδ) hmem
    · exact mul_le_mul_of_nonneg_right hCT hεp
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCT hδ) hmem

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- For the calibrated cell chart, the sampler-specific item 3
holds at every prefix. The sole line premise in `ChartCellItem3`
is the top-shell control at the displayed constants. The later
shells use the folded old-unit multiplier. -/
theorem chartCellItem3 (D : InfraredShellData) :
    ∃ κ₀ c₁ cΓ : ℝ, 0 < κ₀ ∧ 0 < c₁ ∧ 0 < cΓ ∧ ChartCellItem3 D κ₀ c₁ cΓ := by
  obtain ⟨c₁, cΓ, κ₀, hc₁, hcΓ, hκ₀, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  let C := chartTwoStartUnitCandidate D
  have hLoc : C.loc = .sine := rfl
  have hM : 1 ≤ chartInnerLineRadius D := le_max_left _ _
  obtain ⟨κ, b, ε₀, K, hκ, hb, hε₀, hK, H⟩ :=
    C.sineItem3At_of_trim_bound_with_rate_cap hLoc κ₀ hκ₀
      (chartCellSineRem_first_normAt_le D) (chartCellSampler_valid D)
      c₁ cΓ (chartInnerLineRadius D) hc₁ hcΓ hM
  refine ⟨κ₀, c₁, cΓ, hκ₀, hc₁, hcΓ, κ, b, min ε₀ (1 / 96), K, hκ, hb,
    lt_min hε₀ (by norm_num), min_le_right _ _, hK, ?_⟩
  intro ε hε W hp δ hδ hδε hW h J hz P hdata
  refine H ε (hε.trans (min_le_left _ _)) W hp δ hδ hδε hW h J hz P ?_
  intro j hj
  obtain ⟨hν, hv, hQuartic, hr⟩ := hdata (j + 1) (Nat.succ_le_of_lt hj) (Nat.succ_pos j)
  have hlast : KernelChart.z (fun i : Fin (j + 2) => h i.val) = (h (j + 1)).2 := rfl
  exact ⟨hShell κ.property.le hκ (Nat.succ_pos j) (fun i => h i.val)
    (hlast ▸ hr.trans (hε.trans ((min_le_right _ _).trans (by norm_num)))),
    hν, hv, hQuartic, hr⟩

end TiltedIsing.Impl.Reference.GMT17Native
