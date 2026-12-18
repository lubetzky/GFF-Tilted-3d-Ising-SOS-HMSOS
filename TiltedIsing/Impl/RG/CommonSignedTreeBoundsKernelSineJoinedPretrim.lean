-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSlopeCorrection

import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedContract
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import Mathlib.Tactic

/-! # Uniform fixed projection from the incoming joined spatial mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private theorem diameter_weight_le_joined {n : ℕ}
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (x : Fin n → Pt) :
    jetPositionWeight κ s x ≤ Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  apply (Real.sqrt_le_sqrt _).trans (sqrt_diam_le_wickSpatialLength _)
  rcases eq_or_lt_of_le hs with rfl | hs'
  · simpa using Metric.diam_nonneg (s := (wickSpatialSites 0 x : Set (ℝ × ℝ)))
  rw [← le_div_iff₀' hs']
  let A := wickSpatialSites s x
  let d : NNReal := ⟨Metric.diam (A : Set (ℝ × ℝ)) / s, by positivity⟩
  change (jetPositionDiameter x : ℝ) ≤ (d : ℝ)
  apply NNReal.coe_le_coe.mpr
  unfold jetPositionDiameter
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  apply NNReal.coe_le_coe.mp
  change ‖rgIntegerDisplacement (x i - x j)‖ ≤ Metric.diam (A : Set (ℝ × ℝ)) / s
  rw [le_div_iff₀' hs']
  have he : s * ‖rgIntegerDisplacement (x i - x j)‖ =
      dist (s • rgIntegerDisplacement (x i)) (s • rgIntegerDisplacement (x j)) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs,
      jetIntegerDisplacement_sub]
  rw [he]
  exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The original pre-trim norm is controlled by the same weighted
coefficients with the joined spatial weight at the incoming scale. -/
theorem pretrimNorm_le_joinedReweight {p} (K : JetKernel p) (κ b s : ℝ)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    K.pretrimNorm κ b s ≤ (wickJoinedReweight K κ s).pretrimNorm κ b s := by
  unfold JetKernel.pretrimNorm JetKernel.pretrimDegreeNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro a
  simp only [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  unfold RenormalizedCovariantKernel.anchorMass
  apply ENNReal.tsum_le_tsum
  intro x
  simp only [JetKernel.sector, add_zero]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_left_comm ‖(wickJoinedReweight K κ s).value _ a x.val‖, wickJoinedReweight_norm_mul]
  calc
    _ ≤ ‖K.value (n + 2) a x.val‖ * ((s / 2) ^ jetWordOrder a *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (diameter_weight_le_joined κ s hκ hs x.val)
          (pow_nonneg (by positivity) _))
        (norm_nonneg _)
    _ = _ := by ring

private theorem trim_joinedNormAt_le_normAt_add_high [JetSamplingKernel] {p} (K : JetKernel p)
    (D : InfraredShellData) (k : ℕ) (κ b s : ℝ) (hs : 0 ≤ s) :
    wickJoinedNormAt (K.trim D k) κ b s ≤
      (K.trim D k).normAt κ b s + wickJoinedHighMassAt K κ b s := by
  unfold wickJoinedNormAt JetKernel.normAt JetKernel.degreeNorm wickJoinedHighMassAt
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · simp_rw [JetKernel.trim_value_of_degree_ne K D k (n + 2)
      (by omega : n + 2 ≠ 2) (by omega : n + 2 ≠ 4)]
    exact le_add_left le_rfl
  · rw [add_zero, ← mul_assoc]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    rw [(K.trim D k).sectorNorm_eq_at κ s (n + 1) a 0]
    apply ENNReal.tsum_le_tsum
    intro z
    simp only [add_zero, wickSpatialLength_sites_eq_of_degree_le_four (by omega : n + 2 ≤ 4) s hs,
      ← ofReal_norm]
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs _) (Real.exp_nonneg _)), mul_comm _ ‖_‖]
    exact le_rfl

private theorem joinedNormAt_degree_two_reweight {p} (K : JetKernel p) (κ b s : ℝ)
    (hK : ∀ n : ℕ, n ≠ 2 → ∀ a x, K.value n a x = 0) :
    wickJoinedNormAt K κ b s = ENNReal.ofReal (b ^ 2) * wickJoinedNormAt K κ 1 s := by
  unfold wickJoinedNormAt
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp only [Nat.zero_add, Nat.cast_zero, zero_add, one_pow, one_mul]
    rw [ENNReal.ofReal_mul (sq_nonneg b)]
    ac_rfl
  · simp only [hK (n + 2) (by omega), enorm_zero, mul_zero, tsum_zero]

private theorem KernelChart.sineRem_trim_correction_uniform_degree_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ k : ℕ, 0 < k →
        @JetSamplingKernel.Valid D.sampler D.shell k → ∀ K : JetKernel D.p,
          let t := infraredScale D.shell k
          K.FiniteAt κ b t →
          wickJoinedNormAt (D.rem k K) κ b t ≤
            wickJoinedNormAt (@JetKernel.trim D.sampler D.p K D.shell k) κ b t +
              ENNReal.ofReal (C * b ^ 2 * t *
                ∑ wa : Fin 2 × Fin 2, ‖(K.localReadout t).slope wa.1 wa.2‖) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, hbound⟩ := sineSlope_trim_finSum_joinedNormAt_gap_le
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  let s := D.shell.dStar.val
  have hs : 0 < s := D.shell.dStar.property
  obtain ⟨B, hB, hbound⟩ := hbound κ hκ hκcap D.p s 1 hs zero_lt_one
  refine ⟨B / s, div_pos hB hs, ?_⟩
  intro b hb k hk hvalid K t hK
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hgap : infraredScale D.shell (j + 1) ≤ s / 2 := by
    rw [infraredScale_succ]
    exact div_le_div_of_nonneg_right (infraredScale_le_dStar D.shell j) (by norm_num)
  let G (wa : Fin 2 × Fin 2) :=
    (sineSlope D.p wa.1 wa.2).smul ((K.localReadout t).slope wa.1 wa.2)
  let F := JetKernel.finSum G
  have hF₀ (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      F.value n a x = 0 := by
    simp only [F, G, JetKernel.finSum, JetKernel.smul,
      sineSlope_value_eq_zero_of_ne_two _ _ _ hn, mul_zero, Finset.sum_const_zero]
  have hF : ∀ n : ℕ, n ≠ 2 → ∀ a x, (F.trim D.shell (j + 1)).value n a x = 0 := by
    intro n hn a x
    have hrel : (JetKernel.ofRelative D.p (F.trimRelativeCoefficients D.shell (j + 1))).value n a x = 0 := by
      apply JetKernel.ofRelative_support_pred D.p (F.trimRelativeCoefficients D.shell (j + 1))
        (fun {d} _ => d = 2) (by intro d a π; rfl) ?_ n a x hn
      intro d l z hd
      rcases d with _ | _ | _ | _ | d <;>
        simp_all [JetKernel.trimRelativeCoefficients, JetKernel.quarticTrimCoefficient]
    change (if jetIrrelevantWord a then F.value n a x else 0) + _ = 0
    rw [hrel, add_zero, hF₀ n hn]
    simp
  have he : D.rem (j + 1) K = (K.trim D.shell (j + 1)).add ((F.trim D.shell (j + 1)).smul (-1)) :=
    D.sineRem_eq_trim_sub_sineSlopes hD _ K hκ hb hK hvalid
  rw [he]
  refine (wickJoinedNormAt_add_le _ _ κ b t).trans (add_le_add le_rfl ?_)
  rw [wickJoinedNormAt_neg, joinedNormAt_degree_two_reweight _ κ b t hF]
  refine (mul_le_mul_right (hbound D.shell _ hvalid hgap (K.localReadout t).slope) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg b)]
  congr 1
  ring

/-- The actual sine remainder at the next shell is bounded by the incoming
joined pre-trim mass. All constants precede the shell. The high-degree
coefficients retain their joined geometry. The ordinary bound and
the scale-weighted sine slope subtraction pay the low degrees. -/
theorem KernelChart.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 1) →
        ∀ K : JetKernel D.p,
          let s := infraredScale D.shell j
          let t := infraredScale D.shell (j + 1)
          let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
          N < ⊤ → wickJoinedNormAt (D.rem (j + 1) K) κ b t ≤ ENNReal.ofReal C * N := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨c₁, hc₁, hcorr⟩ := D.sineRem_trim_correction_uniform_degree_of_finiteAt hD
  obtain ⟨cS, c₂, hcS, hc₂, htrim⟩ := JetKernel.trim_normAt_le
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro κ hκ hc
  obtain ⟨B, hB, hcorr⟩ := hcorr κ hκ (hc.trans (min_le_left _ _))
  obtain ⟨C₁, C₂, hC₁, hC₂, htrim⟩ := htrim κ hκ (hc.trans (min_le_right _ _))
  obtain ⟨L, hL, hread⟩ := jetLocalReadout_pretrim_bound κ hκ
  let A := 6 * cS * max C₁ C₂
  let C := 4 * B * D.shell.dStar.val * L
  have hA : 0 ≤ A :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hcS))
      ((zero_le_one.trans hC₁).trans (le_max_left _ _))
  have hBscale : 0 ≤ 4 * B * D.shell.dStar.val :=
    mul_nonneg (mul_nonneg (by norm_num) hB.le) D.shell.dStar.property.le
  have hC : 0 ≤ C := mul_nonneg hBscale hL.le
  refine ⟨A + 1 + C, by linarith, ?_⟩
  intro b hb j hvalid K s t N hN
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hst : t = s / 2 := infraredScale_succ D.shell j
  have hpre : K.pretrimNorm κ b s ≤ N := pretrimNorm_le_joinedReweight K κ b s hκ.le hs.le
  have hJ : wickJoinedNormAt K κ b t ≤ N := by
    rw [hst]
    exact wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ.le hs
  have hfin : K.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt K κ b t hκ.le ht.le).trans_lt (hJ.trans_lt hN)
  have hhigh : wickJoinedHighMassAt K κ b t ≤ N := (wickJoinedHighMassAt_le_joinedNormAt _ _ _ _).trans hJ
  have htrim' : wickJoinedNormAt (K.trim D.shell (j + 1)) κ b t ≤ (ENNReal.ofReal A + 1) * N := by
    apply (trim_joinedNormAt_le_normAt_add_high K D.shell (j + 1) κ b t ht.le).trans
    rw [add_mul, one_mul]
    apply add_le_add _ hhigh
    exact (htrim D.shell j hvalid b D.p K).trans (mul_le_mul_right hpre _)
  let M := ((K.localReadout t).magnitude : ℝ)
  have hslope (wa : Fin 2 × Fin 2) : ‖(K.localReadout t).slope wa.1 wa.2‖ ≤ M := by
    have hslot := Finset.le_sup (s := Finset.univ)
      (f := fun u : Fin 2 × Fin 2 => ‖(K.localReadout t).slope u.1 u.2‖₊)
      (Finset.mem_univ wa)
    exact_mod_cast hslot.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hsum : (∑ wa : Fin 2 × Fin 2, ‖(K.localReadout t).slope wa.1 wa.2‖) ≤ 4 * M := by
    simpa using Finset.sum_le_sum (fun wa (_ : wa ∈ Finset.univ) => hslope wa)
  have hM : ENNReal.ofReal M ≤ ENNReal.ofReal (L * b⁻¹ ^ 2) * N := by
    rw [show M = ((K.localReadout (s / 2)).magnitude : ℝ) by dsimp only [M]; rw [hst]]
    exact (hread D.p K b s hb hs).trans (mul_le_mul_right hpre _)
  have hcorr' : ENNReal.ofReal (B * b ^ 2 * t *
      ∑ wa : Fin 2 × Fin 2, ‖(K.localReadout t).slope wa.1 wa.2‖) ≤
      ENNReal.ofReal C * N := by
    have hbscale : 0 ≤ 4 * B * D.shell.dStar.val * b ^ 2 := mul_nonneg hBscale (sq_nonneg b)
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul
      (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D.shell (j + 1))
        (mul_nonneg hB.le (sq_nonneg b))) hsum
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (mul_nonneg (mul_nonneg hB.le (sq_nonneg b)) D.shell.dStar.property.le))).trans ?_
    rw [show B * b ^ 2 * D.shell.dStar.val * (4 * M) =
      (4 * B * D.shell.dStar.val * b ^ 2) * M by ring, ENNReal.ofReal_mul hbscale]
    refine (mul_le_mul_right hM _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hbscale]
    have hbn : b ≠ 0 := by linarith
    congr 2
    dsimp only [C]
    field_simp
  refine (hcorr b hb (j + 1) (by omega) hvalid K hfin).trans
    ((add_le_add htrim' hcorr').trans_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hA zero_le_one,
    ← ENNReal.ofReal_add (add_nonneg hA zero_le_one) hC]

end TiltedIsing.Impl.RG.Packet3
