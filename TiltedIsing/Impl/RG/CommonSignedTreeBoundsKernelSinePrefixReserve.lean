-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineStepBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedFirstRemainder

import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import Mathlib.Tactic

/-! # Degree and activity reserves for the all-depth sine prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- A shell's primitive signed displacement and Gram controls. The
radius is in the current shell units and each shifted endpoint is
charged once. -/
structure SineBranchShellControl {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (κ s c₁ cΓ M : ℝ) where
  shell : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ
  radius : ℝ
  radius_nonneg : 0 ≤ radius
  radius_le : radius ≤ M * s
  displacement : shell.HasDisplacementBound radius
  lines : ∀ (l m : JetLeg) (a b : Option (Fin 2)),
    let F (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
    Summable F ∧ (∑' x, F x) ≤ (c₁ / s) *
      ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
      ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)

/-- Bound the split old-unit local cost from the prescribed coordinate bounds. -/
theorem sineLocalCost_le (D : KernelChart) (b : ℝ) (hb : 1 ≤ b)
    (v : JetFlowLocalVector) (z : ℂ) (ε : ℝ) (hε : ε ≤ 1)
    (hν : ∀ w, ‖v.1 w‖ ≤ ε) (hv : ∀ w a, ‖v.2.1 w a‖ ≤ ε)
    (hLam : ‖v.2.2‖ ≤ ε) (hz : ‖z‖ ≤ ε) :
    D.oldUnitWeightedLocalCost b v z ≤
      (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) * ε := by
  have hmass : (∑ w, ‖v.1 w‖) ≤ 2 * ε := by
    simpa using Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hν w)
  have hparts (wa : Fin 2 × Fin 2) :
      ‖v.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ + ‖z * D.unitJet wa.1 wa.2‖ ≤
        ε + 2 * ε * ‖D.unitJet wa.1 wa.2‖ := by
    have hp : ‖z * D.unitJet wa.1 wa.2‖ ≤ ε * ‖D.unitJet wa.1 wa.2‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    linarith [norm_add_le (v.2.1 wa.1 wa.2) (z * D.unitJet wa.1 wa.2), hv wa.1 wa.2]
  have hslope : (∑ wa : Fin 2 × Fin 2, (‖v.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ +
      ‖z * D.unitJet wa.1 wa.2‖)) ≤ 4 * ε + 2 * ε * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖ := by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum (fun wa (_ : wa ∈ Finset.univ) => hparts wa)
  have hζ : ‖(1 : ℂ) + z‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) z
    rw [norm_one] at h
    linarith
  have hfour : ‖(1 + z) ^ 2 * v.2.2‖ ≤ 4 * ε := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ 2) hLam
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hpow : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb (by norm_num)
  unfold KernelChart.oldUnitWeightedLocalCost
  calc
    _ ≤ b ^ 4 * (∑ w, ‖v.1 w‖) +
        b ^ 4 * ∑ wa : Fin 2 × Fin 2, (‖v.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2‖ +
          ‖z * D.unitJet wa.1 wa.2‖) + b ^ 4 * ‖(1 + z) ^ 2 * v.2.2‖ := by
      gcongr
    _ ≤ _ := by
      have hb₄ : 0 ≤ b ^ 4 := pow_nonneg (zero_le_one.trans hb) _
      have h₁ := mul_le_mul_of_nonneg_left hmass hb₄
      have h₂ := mul_le_mul_of_nonneg_left hslope hb₄
      have h₃ := mul_le_mul_of_nonneg_left hfour hb₄
      nlinarith only [h₁, h₂, h₃]

private theorem sine_memory_succ_le (j : ℕ) :
    memory (3 / 4) 1 0 * jetFlowDecay ^ j ≤ memory (3 / 4) (j + 1) 0 := by
  let a := memory (3 / 4) 1 0
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hqa : jetFlowDecay ≤ a := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num
  have he (k : ℕ) : memory (3 / 4) k 0 = a ^ k := by
    dsimp only [a, memory]
    rw [Nat.sub_zero, Nat.sub_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rw [he (j + 1), pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hqa _) ha

/-- The actual joined sine remainder and its initial-tagged restriction
stay bounded over a prescribed prefix. Retain the activity and degree
reserves on the same witness so the signed series can use the untrimmed
contractions. The endpoint uses the stronger spatial rate. -/
theorem KernelChart.sineRemainder_uniformJoined_with_reserves_of_endpoint
    (D : KernelChart) (hD : D.loc = .sine)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) (c₁ cΓ M : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) :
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
  obtain ⟨cap₁, hc₁', hseed⟩ := D.sineFirst_joinedRemainderMass_of_endpoint hD A hS hSh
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
      have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 2) := by
        rw [hS, hSh]
        exact jetF54SamplingKernel_valid A (j + 2)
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

end TiltedIsing.Impl.RG.Packet3
