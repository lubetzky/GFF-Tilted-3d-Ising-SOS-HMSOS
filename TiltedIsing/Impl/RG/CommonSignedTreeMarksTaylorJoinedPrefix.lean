-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorJoinedFirst

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import Mathlib.Tactic

/-! # Joined ordinary Taylor budgets on an actual prescribed prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem taylor_joined_history_decay_le (j : ℕ) :
    jetFlowDecay ^ j ≤ 2 * memory (3 / 4) (j + 1) 0 := by
  let a := memory (3 / 4) 1 0
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha' : (1 / 2 : ℝ) ≤ a := by
    unfold a memory
    norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
  have hqa : jetFlowDecay ≤ a := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
  have he : memory (3 / 4) (j + 1) 0 = a ^ (j + 1) := by
    dsimp only [a, memory]
    rw [Nat.sub_zero, Nat.sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rw [he, pow_succ]
  calc
    _ ≤ a ^ j := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hqa _
    _ ≤ 2 * (a ^ j * a) := by
      nlinarith only [mul_le_mul_of_nonneg_left ha' (pow_nonneg ha j)]

/-- The actual Taylor recursion has a joined ordinary and initial-tagged
remainder budget. The old-unit inputs, the shell-zero input and the
stronger Gram reserve all use the same rate and degree weight. -/
theorem KernelChart.taylorRemainder_uniformJoined_with_reserves_of_endpoint
    (D : KernelChart) (hD : D.loc = .taylor)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) (c₁ cΓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b → ∀ x₀ : ℝ, 0 < x₀ →
      ∃ ε₀ C B : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < B ∧ B * ε₀ ≤ x₀ ∧
      ε₀ ≤ 1 / 96 ∧ 2 * (c₁ / cΓ) * (B * ε₀) ≤ 1 ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1) ∧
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
            Nonempty (JetKernelTreeShellControl (D.oldUnitPair H)
              (κ.val * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell (j + 1)) c₁ cΓ) ∧
            (∀ w, ‖(h (j + 1)).1.1 w‖ ≤ ε.val) ∧
            (∀ w a, ‖(h (j + 1)).1.2.1 w a‖ ≤ ε.val) ∧
            ‖(h (j + 1)).1.2.2‖ ≤ ε.val ∧ ‖(h (j + 1)).2‖ ≤ ε.val) →
          let V : JetKernel D.p := hp ▸ W.toJetKernel
          let R (j : ℕ) := (D.rootOut V h j).map (D.rem (j + 1))
          (∀ j ≤ J,
            let s := infraredScale D.shell (j + 1)
            (∑' a, wickJoinedNormAt ((R j).term a) κ.val b s) ≤ ENNReal.ofReal (C * ε.val) ∧
            (∑' a : {a : (R j).Ix // (R j).initialR a = true}, wickJoinedNormAt ((R j).term a.val) κ.val b s) ≤
              ENNReal.ofReal (C * δ * memory (3 / 4) (j + 1) 0)) ∧
          (∀ j < J,
            let H : Hist (j + 1) := fun i => h i.val
            let s := infraredScale D.shell (j + 1)
            let Q := D.taylorMarkInput H (R j)
            (∑' i, wickJoinedNormAt (Q.term i) κ.val b s) ≤ ENNReal.ofReal (B * ε.val) ∧
            (∑' i : {i : Q.Ix // Q.initialR i = true}, wickJoinedNormAt (Q.term i.val) κ.val b s) ≤
              ENNReal.ofReal (C * δ * memory (3 / 4) (j + 1) 0)) := by
  obtain ⟨cap₁, hc₁', hfirst⟩ := D.taylorFirst_joinedRemainderMass_of_prepared hD
  obtain ⟨cap₂, hc₂', hstep⟩ := D.taylorRemainder_step_joinedMass_of_joined hD
  refine ⟨min cap₁ cap₂, lt_min hc₁' hc₂', fun κ hκ => ?_⟩
  obtain ⟨C₀, hC₀, hfirst⟩ := hfirst κ.val κ.property (hκ.trans (min_le_left _ _))
  obtain ⟨Cb, Cs, hCb, hCs, hstep⟩ := hstep κ.val κ.property (hκ.trans (min_le_right _ _))
  let a := jetFlowCarryDecay
  let d := jetFlowDecay
  let gap := d - a
  have hgap : 0 < gap := sub_pos.mpr jetSharp_rate_gap
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hd : 0 ≤ d := Real.rpow_nonneg (by norm_num) _
  have hd₁ : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hJs : 0 < jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  obtain ⟨b₀, hb₀, hg₀, hself⟩ := jetFlow_choose_degree
    (2 * Cs / (4 * jetKernelOneStepSelfConstant)) ((5 / 4) * cΓ)
  refine ⟨b₀, hb₀, fun b hbb₀ x₀ hx₀ => ?_⟩
  have hb := hb₀.trans hbb₀
  have hb' := zero_lt_one.trans_le hb
  have hdegree : Real.sqrt ((5 / 4) * cΓ) / b ≤ Real.sqrt ((5 / 4) * cΓ) / b₀ :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (zero_lt_one.trans_le hb₀) hbb₀
  have hg : 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 0.09 := by linarith only [hg₀, hdegree]
  let τ := Real.sqrt cΓ / b
  have hτ : τ ≤ Real.sqrt ((5 / 4) * cΓ) / b := by
    apply div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) hb'.le
    linarith
  let L := Cs * τ ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hL' : L ≤ gap / 4 := by
    have he : 4 * (2 * Cs / (4 * jetKernelOneStepSelfConstant)) * jetKernelOneStepSelfConstant = 2 * Cs := by
      field_simp
    rw [he] at hself
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ τ by positivity) (hτ.trans hdegree) 2) hCs.le
    change 2 * Cs * (Real.sqrt ((5 / 4) * cΓ) / b₀) ^ 2 ≤ gap / 2 at hself
    dsimp only [L]
    linarith only [hself, h]
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve ζ hz
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith
  have hres (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * τ ≤ 1 := by
    linarith [hreserve ζ hz]
  obtain ⟨Cseed, hCseed, hinput₀⟩ := D.taylorFirst_preparedJoinedMass_of_endpoint hD κ b hb
  let U := ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hunit (w a : Fin 2) : ‖D.unitJet w a‖ ≤ U :=
    Finset.single_le_sum (f := fun wa : Fin 2 × Fin 2 => ‖D.unitJet wa.1 wa.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (w, a))
  let P := (6 * b ^ 2 + b ^ 4) * (1 + 2 * U) + (b * 2) ^ 4
  have hP : 0 < P := by dsimp only [P]; positivity
  let C := max P (max Cseed (C₀ * Cseed))
  have hC : 0 < C := hP.trans_le (le_max_left _ _)
  let B := C + P
  have hB : 0 < B := add_pos hC hP
  have hBC : B ≤ 2 * C := by dsimp only [B]; linarith [le_max_left P (max Cseed (C₀ * Cseed))]
  have hCB : Cseed ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right hP.le))
  let ratio := c₁ / cΓ
  have hratio : 0 < ratio := div_pos hc₁ hcΓ
  let T := Cb * ratio
  have hT : 0 < T := mul_pos hCb hratio
  let E' := min (1 / 96 : ℝ) (min b⁻¹ (min (1 / (2 * ratio * B)) ((gap / 4) / (T * B))))
  let E := min E' (x₀ / B)
  have hE' : 0 < E' := lt_min (by norm_num) (lt_min (inv_pos.mpr hb')
    (lt_min (by positivity) (div_pos (by positivity) (by positivity))))
  have hE : 0 < E := lt_min hE' (div_pos hx₀ hB)
  have hE₀ : B * E ≤ x₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_right _ _)
  have hE₁ : E ≤ 1 / 96 := (min_le_left _ _).trans (min_le_left _ _)
  have hE₂ : E ≤ b⁻¹ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hE₃ : 2 * ratio * (B * E) ≤ 1 := by
    have h : E ≤ 1 / (2 * ratio * B) := (min_le_left _ _).trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    have h' := (le_div_iff₀ (show 0 < 2 * ratio * B by positivity)).mp h
    nlinarith only [h']
  have hE₄ : T * (B * E) ≤ gap / 4 := by
    have h : E ≤ (gap / 4) / (T * B) := (min_le_left _ _).trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    nlinarith only [(le_div_iff₀ (mul_pos hT hB)).mp h]
  refine ⟨E, 2 * C, B, hE, by positivity, hB, hE₀, hE₁, hE₃, hreserve, ?_⟩
  intro θ ε hε W hp δ hδ hδε hW h J hz₀ S₀ hdata V R
  have heps := hδ.trans hδε
  have hzcap := hε.trans hE₁
  have hBε : 0 ≤ B * ε.val := by positivity
  have hsmall' : 2 * ratio * (B * ε.val) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε hB.le) (by positivity)).trans hE₃
  have hsmall : ratio * (B * ε.val) ≤ 1 := by nlinarith only [hsmall', mul_nonneg hratio.le hBε]
  have hforce : T * (B * ε.val) ≤ gap / 4 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε hB.le) hT.le).trans hE₄
  let Y (j : ℕ) := ∑' a, wickJoinedNormAt ((R j).term a) κ.val b (infraredScale D.shell (j + 1))
  let Z (j : ℕ) := ∑' a : {a : (R j).Ix // (R j).initialR a = true},
    wickJoinedNormAt ((R j).term a.val) κ.val b (infraredScale D.shell (j + 1))
  let m (j : ℕ) := C * δ * d ^ j
  let H₀ : Hist 0 := fun i => h i.val
  have hbe : b ≤ ε.val⁻¹ := (le_inv_comm₀ hb' ε.property.1).mpr (hε.trans hE₂)
  have hzeroInput := hinput₀ ε hbe W hp δ hδ hW H₀ hz₀
  have hv₀ : @JetSamplingKernel.Valid D.sampler D.shell 1 := by
    rw [hS, hSh]
    exact jetF54SamplingKernel_valid A 1
  have hκrate : κ.val * Real.sqrt (Real.sqrt 2) ≤ θ.val := by
    have hroot : Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    change κ.val * Real.sqrt (Real.sqrt 2) ≤ Real.sqrt 2 * κ.val
    rw [mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left hroot κ.property.le
  have hsmall₀ : ratio * (Cseed * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul hCB hδε hδ hB.le) hratio.le).trans hsmall
  have hres₀ : 1 / Real.sqrt 2 + 4 * τ ≤ 1 := by simpa using hres 1 (by norm_num)
  have hy₀ := hfirst V h hz₀ hv₀ hb (S₀.lowerRate (mul_nonneg κ.property.le (Real.sqrt_nonneg _)) hκrate) hres₀
    (Cseed * δ) (by positivity) hsmall₀ hzeroInput
  have hseed : Y 0 ≤ ENNReal.ofReal (C * δ) := hy₀.trans (ENNReal.ofReal_le_ofReal (by
    have hc : C₀ * Cseed ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_right hc hδ]))
  have hQ (j : ℕ) (hj : j < J) (hY : Y j ≤ ENNReal.ofReal (C * ε.val)) :
      let H : Hist (j + 1) := fun i => h i.val
      let Q := D.taylorMarkInput H (R j)
      (∑' a, wickJoinedNormAt (Q.term a) κ.val b (infraredScale D.shell (j + 1))) ≤
        ENNReal.ofReal (B * ε.val) := by
    intro H Q
    obtain ⟨_, hν, hloc, hRatio, hz⟩ := hdata j hj
    have hh := (D.taylorMarkInput_joinedMass_le hD H (R j) κ.val b ε.val U hb'.le heps
      (hzcap.trans (by norm_num)) hU hunit hν hloc hRatio hz).trans (add_le_add le_rfl hY)
    exact hh.trans_eq (by
      rw [← ENNReal.ofReal_add (mul_nonneg hP.le heps) (mul_nonneg hC.le heps)]
      congr 1
      dsimp only [B]
      ring)
  have hrec (j : ℕ) (hj : j ≤ J) : Y j ≤ ENNReal.ofReal (C * ε.val) ∧ Z j ≤ ENNReal.ofReal (m j) := by
    induction j with
    | zero =>
      refine ⟨hseed.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hδε hC.le)), ?_⟩
      let e : {a : (R 0).Ix // (R 0).initialR a = true} → (R 0).Ix := Subtype.val
      have hinj : Function.Injective e := Subtype.val_injective
      have hsub : Z 0 ≤ Y 0 := ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun a => wickJoinedNormAt ((R 0).term a) κ.val b (infraredScale D.shell 1))
      exact hsub.trans (hseed.trans_eq (by simp [m]))
    | succ j ih =>
      have hj' : j < J := by omega
      obtain ⟨hy, hz⟩ := ih hj'.le
      obtain ⟨⟨S⟩, _, _, _, hzloc⟩ := hdata j hj'
      let H : Hist (j + 1) := fun i => h i.val
      have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 2) := by
        rw [hS, hSh]
        exact jetF54SamplingKernel_valid A (j + 2)
      have hr : ‖1 + KernelChart.z H - 1‖ ≤ 1 / 96 := by
        rw [add_sub_cancel_left]
        exact hzloc.trans hzcap
      have hm : 0 ≤ m j := by dsimp only [m]; positivity
      obtain ⟨ho, hot⟩ := hstep V h j hvalid hb S (hzloc.trans hzcap) (hres _ hr)
        (B * ε.val) (C * ε.val) (m j) hBε (by positivity) hm hsmall hy hz (hQ j hj' hy)
      have hlin : L * B ≤ (gap / 2) * C := by
        exact (mul_le_mul_of_nonneg_left hBC hL).trans (by nlinarith only [mul_le_mul_of_nonneg_right hL' hC.le])
      have hnonlin : T * (B * ε.val) ^ 2 ≤ (gap / 2) * (C * ε.val) := by
        have hx := mul_le_mul_of_nonneg_right hforce hBε
        have hbc := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBC (show 0 ≤ gap / 4 by positivity)) heps
        nlinarith only [hx, hbc]
      refine ⟨ho.trans (ENNReal.ofReal_le_ofReal ?_), hot.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      · change a * (C * ε.val) + L * (B * ε.val) + T * (B * ε.val) ^ 2 ≤ C * ε.val
        have hdC := mul_le_mul_of_nonneg_right hd₁ (show 0 ≤ C * ε.val by positivity)
        dsimp only [gap] at hlin hnonlin
        nlinarith only [mul_le_mul_of_nonneg_right hlin heps, hnonlin, hdC]
      · change (a + L + T * (B * ε.val)) * m j ≤ m (j + 1)
        have hq : a + L + T * (B * ε.val) ≤ d := by dsimp only [gap] at hL' hforce; linarith
        exact (mul_le_mul_of_nonneg_right hq hm).trans_eq (by simp [m, pow_succ, mul_assoc, mul_comm, mul_left_comm])
  have tagged (j : ℕ) (hj : j ≤ J) : Z j ≤ ENNReal.ofReal (2 * C * δ * memory (3 / 4) (j + 1) 0) := by
    apply (hrec j hj).2.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp only [m]
    nlinarith only [mul_le_mul_of_nonneg_left (taylor_joined_history_decay_le j) (mul_nonneg hC.le hδ)]
  refine ⟨fun j hj => ⟨(hrec j hj).1.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_nonneg hC.le heps])),
    tagged j hj⟩, ?_⟩
  intro j hj H s Q
  exact ⟨hQ j hj (hrec j hj.le).1, (D.taylorMarkInput_taggedJoinedMass_eq H (R j) κ.val b s).le.trans (tagged j hj.le)⟩

end TiltedIsing.Impl.RG.Packet3
