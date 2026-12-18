-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineFirstItem3
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineReadoutBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePositiveSeries

import Mathlib.Tactic

/-! # All-depth item 3 on the fixed sine chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem sine_memory_previous_le (j : ℕ) :
    memory (3 / 4) (j + 1) 0 ≤ 2 * memory (3 / 4) (j + 2) 0 := by
  calc
    _ ≤ (2 : ℝ) ^ (1 + (-(3 / 4 : ℝ)) * ((j + 2 : ℕ) : ℝ)) := by
      unfold memory
      rw [Nat.sub_zero]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith
    _ = _ := by rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_one]; rfl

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
theorem KernelChart.sineItem3At_of_endpoint_with_rate_cap
    (D : KernelChart) (hD : D.loc = .sine)
    (κ₀ : ℝ) (hκ₀ : 0 < κ₀)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hSh : D.shell = A.shell) (c₁ cΓ M : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) :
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
  obtain ⟨cap₀, hcap₀, hfirst⟩ := D.sineFirst_item3At_of_endpoint hD A hS hSh
  obtain ⟨cap₁, hcap₁, hread⟩ := D.sineRootInput_readoutMass_of_splitBudget hD
  obtain ⟨κ, b, E, C, B, hκcap, hb, hE, hC, hB, hE96, hEsmall, hreserve, hdepth⟩ :=
    D.sineRemainder_uniformJoined_with_reserves_of_endpoint hD (min κ₀ (min cap₀ cap₁))
      (lt_min hκ₀ (lt_min hcap₀ hcap₁)) A hS hSh c₁ cΓ M hc₁ hcΓ hM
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
    have hvalid : @JetSamplingKernel.Valid D.sampler D.shell (j + 2) := by
      rw [hS, hSh]
      exact jetF54SamplingKernel_valid A (j + 2)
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
