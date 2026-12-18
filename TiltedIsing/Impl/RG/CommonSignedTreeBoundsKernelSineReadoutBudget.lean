-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSelfPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout

import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # Positive-depth sine readout sums on the actual outgoing addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem sineReadout_sum_le_of_normAt {p : Fin 2 → ℝ × ℝ} {I : Type}
    (K : I → JetKernel p) {κ b s L : ℝ}
    (hread : ∀ V : JetKernel p, V.FiniteAt κ b s →
      ENNReal.ofReal (V.localReadout s).magnitude ≤ ENNReal.ofReal L * V.normAt κ b s)
    (hK : (∑' i, (K i).normAt κ b s) < ⊤) :
    (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((K i).localReadout s)‖) ≤
      ENNReal.ofReal L * (∑' i, (K i).normAt κ b s) := by
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i =>
    (ENNReal.ofReal_le_ofReal (jetPropagatorMark_encode_norm_le _)).trans
      (hread (K i) ((ENNReal.le_tsum i).trans_lt hK))

/-- The split budget bounds both readout masses and gives fixed-shell
absolute convergence before localization. The constants precede scale
and all incoming histories. -/
theorem KernelChart.sineRootInput_readoutMass_of_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ →
      ∃ L : ℝ, 0 < L ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (M : ℝ) (S : SineBranchShellControl (D.oldUnitPair H) κ
          (infraredScale D.shell (j + 1)) c₁ cΓ M),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let z := KernelChart.z H
        let ζ := 1 + z
        let c := (H (Fin.last (j + 1))).1
        ∀ ε x m : ℝ, 0 ≤ ε → 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
        ‖z‖ ≤ 1 / 96 → ‖z‖ ≤ ε →
        (∀ w, ‖c.1 w‖ ≤ ε) → (∀ w a, ‖c.2.1 w a‖ ≤ ε) → ‖c.2.2‖ ≤ ε →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (∀ i, (R.term i).IsIrrelevant) →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal x →
        (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
          ENNReal.ofReal m →
        (∑' i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix,
          ∑ u : sineAddressComponents i, D.sineInputActivity H R i u κ b s S.radius) ≤ ENNReal.ofReal x →
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (D.pair H)
        let F (i : O.Ix) := ENNReal.ofReal ‖jetFlowLocalEncode ((O.term i).localReadout t)‖
        (∑' i, (O.term i).normAt κ b t) < ⊤ ∧
          (∑' i, F i) ≤ ENNReal.ofReal (L * (ε + x)) ∧
          (∑' i : {i : O.Ix // O.initialR i = true}, F i.val) ≤ ENNReal.ofReal (L * m) := by
  obtain ⟨cap, hcap, hbranch⟩ := D.sinePreparedBranch_joinedMass_of_splitBudget hD
  refine ⟨cap, hcap, fun κ hκ hκcap b c₁ cΓ hb hc₁ hcΓ => ?_⟩
  obtain ⟨_, _, hbranch⟩ := hbranch κ hκ hκcap
  obtain ⟨N, hN, hread⟩ := jetLocalReadout_norm_bound κ hκ
  let Lr := N * b⁻¹ ^ 2
  let A := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  let P := 4 * b ^ 4
  let K := 7 + 4 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
  let L := K + Lr * (A * (1 + P) + 2)
  have hLr : 0 ≤ Lr := by positivity
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hA : 0 ≤ A := by positivity
  have hP : 0 ≤ P := by positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL : 0 < L := by dsimp only [L, K]; positivity
  refine ⟨L, hL, ?_⟩
  intro j H R M S hvalid s t z ζ c ε x m hε hx hm hsmall hz hzε hν hv hq hreserve hI hR hR0 hactivity U O F
  have hs := S.shell.scale_pos
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have he : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hb' := zero_lt_one.trans_le hb
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have hne : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) z
    rw [norm_one] at hh
    dsimp only [ζ]
    linarith
  have hq' : b ^ 4 * ‖ζ ^ 2 * c.2.2‖ ≤ P * ε := by
    rw [norm_mul, norm_pow, mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ₂ 2) hq (norm_nonneg _) (by norm_num))
      (pow_nonneg hb'.le _)).trans_eq (by ring)
  have hRf := hR.trans_lt ENNReal.ofReal_lt_top
  have hRpoint i : wickJoinedNormAt (R.term i) κ b s < ⊤ := (ENNReal.le_tsum i).trans_lt hRf
  obtain ⟨hcarry, hcarryRead, hcarry₀⟩ :=
    D.sineRootInput_carry_readout_of_split hD H R hκ hb' hε hz hzε hν hv hq hI hRf
  obtain ⟨hself, hself₀⟩ :=
    D.sineRootInput_self_pretrimMass_of_finiteAt hD H R hκ.le hb' S.shell hζ hreserve hRpoint
  obtain ⟨hbr, hbr₀⟩ :=
    (hbranch H R hvalid S.shell S.displacement S.radius_nonneg rfl hb hRpoint S.lines hne
      hreserve x m hx hm hsmall hactivity hR0).2
  let I := JetKernelOneStepCanonicalSelfIndex × U.Ix
  let J := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
  let FI (i : I) := O.term (.inr (.inl i))
  let FJ (i : J) := O.term (.inr (.inr i))
  have hnorm (V : JetKernel D.p) :
      V.normAt κ b t ≤ (wickJoinedReweight V κ s).pretrimNorm κ b s := by
    rw [he]
    exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le (by positivity)).trans
      (wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ.le hs)
  have hnormSum {E : Type} (G : E → JetKernel D.p) :
      (∑' i, (G i).normAt κ b t) ≤ ∑' i, (wickJoinedReweight (G i) κ s).pretrimNorm κ b s :=
    ENNReal.tsum_le_tsum (fun i => hnorm (G i))
  let I₀ := {i : I // O.initialR (.inr (.inl i)) = true}
  let J₀ := {i : J // O.initialR (.inr (.inr i)) = true}
  let GI (i : I₀) := FI i.val
  let GJ (i : J₀) := FJ i.val
  have hIn : (∑' i, (FI i).normAt κ b t) ≤ ENNReal.ofReal (A * (x + P * ε)) := by
    apply (hnormSum FI).trans
    apply hself.trans
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_add hx (mul_nonneg hP hε)]
    exact mul_le_mul_right (add_le_add hR (ENNReal.ofReal_le_ofReal hq')) _
  have hI0 : (∑' i, (GI i).normAt κ b t) ≤ ENNReal.ofReal (A * m) := by
    apply (hnormSum GI).trans
    apply hself₀.trans
    rw [ENNReal.ofReal_mul hA]
    exact mul_le_mul_right hR0 _
  have hJn : (∑' i, (FJ i).normAt κ b t) ≤ ENNReal.ofReal (2 * x) := by
    apply (hnormSum FJ).trans (hbr.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hx]
  have hJ0 : (∑' i, (GJ i).normAt κ b t) ≤ ENNReal.ofReal (2 * m) := by
    apply (hnormSum GJ).trans (hbr₀.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith only [mul_le_mul_of_nonneg_right hsmall hm]
  have hr (V : JetKernel D.p) (hV : V.FiniteAt κ b t) := hread D.p V b t hb ht hV
  have hbnd {I : Type} (G : I → JetKernel D.p) (y : ℝ)
      (hG : (∑' i, (G i).normAt κ b t) ≤ ENNReal.ofReal y) :
      (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((G i).localReadout t)‖) ≤
        ENNReal.ofReal (Lr * y) := by
    rw [ENNReal.ofReal_mul hLr]
    exact (sineReadout_sum_le_of_normAt G hr (hG.trans_lt ENNReal.ofReal_lt_top)).trans
      (mul_le_mul_right hG _)
  obtain ⟨hF, hF₀⟩ := U.contract_sum_split (D.pair H) F
  refine ⟨?_, ?_, ?_⟩
  · rw [(U.contract_sum_split (D.pair H) (fun i => (O.term i).normAt κ b t)).1]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hcarry, hIn.trans_lt ENNReal.ofReal_lt_top⟩,
      hJn.trans_lt ENNReal.ofReal_lt_top⟩
  · rw [hF]
    have hIread := hbnd FI _ hIn
    have hJread := hbnd FJ _ hJn
    apply (add_le_add (add_le_add hcarryRead hIread) hJread).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (b := x) hx : ε ≤ ε + x) hK
    have h₂ : x + P * ε ≤ (1 + P) * (ε + x) := by nlinarith only [hε, mul_nonneg hP hx]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hLr hA)
    have h₄ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (b := ε) hε : x ≤ ε + x)
      (mul_nonneg hLr (by norm_num : (0 : ℝ) ≤ 2))
    dsimp only [L]
    nlinarith only [h₁, h₃, h₄]
  · rw [hF₀]
    change (∑' i : {i : U.Ix // U.initialR i = true},
      ENNReal.ofReal ‖jetFlowLocalEncode ((U.term i.val).localReadout t)‖) + _ + _ ≤ _
    rw [hcarry₀, zero_add]
    have hIread := hbnd GI _ hI0
    have hJread := hbnd GJ _ hJ0
    exact (add_le_add hIread hJread).trans (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_nonneg (mul_nonneg (mul_nonneg hLr hA) hP) hm
      dsimp only [L]
      nlinarith only [hh, mul_nonneg hK hm])

end TiltedIsing.Impl.RG.Packet3
