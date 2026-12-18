-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRatioMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaylorCarryObserve

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity
import Mathlib.Tactic

/-! # The dimensionless ordinary observation at the wide weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- On each positive shell the ordinary readout and fixed trim have one
linear activity bound at the wide weight. Only the contracted rows use
the raw norm on the sine chart. Its carried local readouts are taken in
dimensionless units. -/
theorem KernelChart.item4_ordinaryObservation_of_trim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b M c₁ cΓ A : ℝ, 1 ≤ b → 1 ≤ M → 0 < c₁ → 0 < cΓ → 0 ≤ A →
        Real.sqrt cΓ / b ≤ 6 / 125 →
      ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) (ε radius : ℝ),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        0 ≤ ε → ε ≤ e₀ → 0 ≤ radius →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ := 1 + KernelChart.z H
        ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
        (∀ i, (R.term i).IsIrrelevant) →
        (∑' i, wickJoinedNormAt (R.term i) κ b s) ≤ ENNReal.ofReal (A * ε) →
        (∃ S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let F (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable F ∧ (∑' x, F x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (rescalePairing g ζ)
        (∑' i, wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b t) ≤ ENNReal.ofReal (A * ε) →
        (∑' i, D.item4OutputActivity (j + 1) κ b (O.term i)) ≤ ENNReal.ofReal (C * ε) := by
  obtain ⟨cap₀, hcap₀, hPre⟩ := D.item4_contractedObservation_pretrim_of_trim
  obtain ⟨cap₁, hcap₁, hOut⟩ := D.item4_ordinaryObservation_of_carry_and_pretrim
  refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, fun κ hκ hκcap => ?_⟩
  obtain ⟨L, hL, hOut⟩ := hOut κ hκ (hκcap.trans (min_le_right _ _))
  intro b M c₁ cΓ A hb hM hc₁ hcΓ hA hGram
  obtain ⟨B, e₀, hB, he₀, hPre⟩ :=
    hPre κ hκ (hκcap.trans (min_le_left _ _)) b M c₁ cΓ A hb hM hc₁ hcΓ hA hGram
  let e := min e₀ (1 / 96)
  have he : 0 < e := lt_min he₀ (by norm_num)
  let S := 7 + 4 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖
  have hS : 0 < S := by dsimp only [S]; positivity
  suffices hCarry : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ {j : ℕ}
      (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p) (ε : ℝ),
      0 ≤ ε → ε ≤ e → ‖(H (Fin.last (j + 1))).1‖ ≤ ε → ‖KernelChart.z H‖ ≤ ε →
      (∀ i, (R.term i).IsIrrelevant) →
      (∑' i, wickJoinedNormAt (R.term i) κ b (infraredScale D.shell (j + 1))) ≤ ENNReal.ofReal (A * ε) →
      let U := D.rootInput H (R.insert (D.oldLocal H))
      let O := U.contract (rescalePairing g (1 + KernelChart.z H))
      (∑' i, wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b (infraredScale D.shell (j + 2))) ≤
        ENNReal.ofReal (A * ε) →
      (∑' i, ENNReal.ofReal ‖jetFlowLocalEncode ((U.term i).localReadout (infraredScale D.shell (j + 2)))‖) ≤
        ENNReal.ofReal (L₀ * ε) by
    obtain ⟨L₀, hL₀, hCarry⟩ := hCarry
    refine ⟨A + L₀ + L * B, e, by positivity, he, ?_⟩
    intro j H R g ε radius hv hε he' hr s t ζ hLoc hz hI hM₀ hG hLines U O hTrim
    have hPre := hPre H R g ε radius hv hε (he'.trans (min_le_left _ _)) hr hLoc hz hM₀ hG hLines
    have hRead := hCarry H R g ε hε he' hLoc hz hI hM₀ hTrim
    exact (hOut U _ b (A * ε) (L₀ * ε) (B * ε) hb (mul_nonneg hA hε) (mul_nonneg hL₀.le hε)
      (mul_nonneg hB.le hε) hv hTrim hRead hPre).trans_eq (congrArg ENNReal.ofReal (by ring))
  cases hD : D.loc
  · obtain ⟨K, hK, hRaw⟩ := D.item4_taylorCarry_rawMass_of_trim hD κ b hκ hb
    obtain ⟨N, hN, hRead⟩ := D.item4_outputActivity_sum_le_of_raw_and_trim κ hκ
    let L₀ := 1 + A + N * b⁻¹ ^ 2 * (K + A)
    refine ⟨L₀, by dsimp only [L₀]; positivity, ?_⟩
    intro j H R g ε hε hεcap hLoc hz hI hM₀ U O hTrim
    have hRaw := hRaw H R ε (A * ε) hε
      ((hεcap.trans (min_le_right _ _)).trans (by norm_num)) (mul_nonneg hA hε)
      hLoc hz (hz.trans (hεcap.trans (min_le_right _ _))) hI hM₀
    have hCarryTrim := (ENNReal.tsum_comp_le_tsum_of_injective (f := Sum.inl) Sum.inl_injective
      (fun i : O.Ix => wickJoinedNormAt (D.rem (j + 2) (O.term i)) κ b (infraredScale D.shell (j + 2)))).trans hTrim
    let K' (i : U.Ix) := U.term i
    have h₀ := hRead b hb (j + 1) K' _ _
      (add_nonneg (mul_nonneg hK.le hε) (mul_nonneg hA hε)) (mul_nonneg hA hε) hRaw hCarryTrim
    refine (ENNReal.tsum_le_tsum (g := fun i : U.Ix => D.item4OutputActivity (j + 1) κ b (K' i))
      (fun _ => le_add_of_nonneg_left bot_le)).trans (h₀.trans (ENNReal.ofReal_le_ofReal ?_))
    dsimp only [L₀]
    nlinarith only [hε]
  · refine ⟨S, hS, ?_⟩
    intro j H R g ε hε hεcap hLoc hz hI hM₀ U O hTrim
    have hNu w : ‖(H (Fin.last (j + 1))).1.1 w‖ ≤ ε :=
      (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans hLoc)
    have hSlope w a : ‖(H (Fin.last (j + 1))).1.2.1 w a‖ ≤ ε :=
      (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans hLoc)))
    have hQ : ‖(H (Fin.last (j + 1))).1.2.2‖ ≤ ε := (norm_snd_le _).trans ((norm_snd_le _).trans hLoc)
    exact (D.sineRootInput_carry_readout_of_split hD H R hκ (zero_lt_one.trans_le hb) hε
      (hz.trans (hεcap.trans (min_le_right _ _))) hz hNu hSlope hQ hI (hM₀.trans_lt ENNReal.ofReal_lt_top)).2.1

end TiltedIsing.Impl.RG.Packet3
