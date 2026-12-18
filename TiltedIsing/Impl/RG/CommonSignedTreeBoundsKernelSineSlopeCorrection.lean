-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelQuadraticTrimGap
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineFixedTrim

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.JetKernelTrimNormAssembly
import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import TiltedIsing.Impl.RG.JetKernelGeneralTrimSectors
import Mathlib.Tactic

/-! # The fixed sampler applied to the sine readout slope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem quadraticTrim_inputMass_at_scale_le {p} (K : JetKernel p) (κ s : ℝ) :
    (∑ b : Fin 2 → JetMultiIndex,
      if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, ∑' z : Pt,
        ENNReal.ofReal (s ^ (∑ i, (b i).order) * jetPositionWeight κ s ![0, z]) *
          ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ else 0) ≤
      (Nat.factorial 2 : ENNReal) * K.degreeNorm κ s 0 := by
  unfold JetKernel.degreeNorm
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul, tsum_fintype]
  rw [← (jetWordSplitEquiv 2).symm.sum_comp (fun a : Fin 2 → JetLeg => K.sectorNorm κ s 1 a),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · apply Finset.sum_le_sum
    intro α _
    change _ ≤ K.sectorNorm κ s 1 (fun i => (α i, b i))
    rw [K.sectorNorm_eq_at κ s 1 _ 0]
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq
      (fun x : RGAnchoredPositionTuple 1 => ENNReal.ofReal
        (‖K.value 2 (fun i => (α i, b i)) (fun i => x.val i + 0)‖ *
          (s ^ jetWordOrder (fun i => (α i, b i)) * jetPositionWeight κ s x.val)))]
    apply ENNReal.tsum_le_tsum
    intro z
    let v := K.value 2 (fun i => (α i, b i)) ![0, z]
    let W := s ^ (∑ i, (b i).order) * jetPositionWeight κ s ![0, z]
    simp only [add_zero]
    change ENNReal.ofReal W * ‖v‖ₑ ≤ ENNReal.ofReal (‖v‖ * W)
    rw [ENNReal.ofReal_mul (norm_nonneg v), ofReal_norm, mul_comm]
  · exact bot_le

private theorem sineSlope_retainIrrelevant_eq_zero (p : Fin 2 → ℝ × ℝ) (w e : Fin 2) :
    (sineSlope p w e).retainIrrelevant = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then (sineSlope p w e).value n a x else 0) = 0
  by_cases ha : jetIrrelevantWord a
  · rw [if_pos ha]
    by_cases hn : n = 2
    · subst n
      apply sineSlope_value_eq_zero_of_no_perm
      intro π hπ
      have ho := ha.2.1 rfl
      rw [← jetWordOrder_comp a π, hπ] at ho
      simp [jetWordOrder, jetQuadraticWord, Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero] at ho
    · exact sineSlope_value_eq_zero_of_ne_two p w e hn a x
  · rw [if_neg ha]

/-- The literal sine-slope kernel, after sampling, has only a
quadratic remainder. The two powers of the sampled jet order pay
the quadratic engineering factor and leave one power of the gap. -/
theorem sineSlope_trim_normAt_gap_le [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → ∀ s : ℝ, 0 < s → infraredScale D k ≤ s / 2 →
        ∀ (p : Fin 2 → ℝ × ℝ) (w e : Fin 2) (b : ℝ), 0 ≤ b →
        let t := infraredScale D k
        let J := sineSlope p w e
        (J.trim D k).normAt κ b t ≤ ENNReal.ofReal (C * (t / s)) * J.normAt κ b s := by
  obtain ⟨c, hc, hh⟩ := wickQuadraticTrimCoefficient_mass_gap_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hh⟩ := hh κ hκ hκc
  refine ⟨6 * C, by positivity, ?_⟩
  intro D k hvalid s hs hgap p w e b hb t J
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let f := J.trimRelativeCoefficients D k
  have hJ : J.trim D k = JetKernel.ofRelative p f := by
    unfold JetKernel.trim
    rw [sineSlope_retainIrrelevant_eq_zero]
    apply JetKernel.ext_value
    funext n a x
    change 0 + _ = _
    rw [zero_add]
  have hf (n : ℕ) (hn : n ≠ 1) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) :
      f n a z = 0 := by
    rcases n with _ | _ | _ | _ | n
    all_goals simp only [f, JetKernel.trimRelativeCoefficients]
    · contradiction
    · simp [JetKernel.quarticTrimCoefficient, J, sineSlope_value_eq_zero_of_ne_two p w e (by decide : 4 ≠ 2)]
  have hq := hh D k hvalid s hs hgap J
  have hrelative :
      jetRelativeMass f κ t 1 ≤ ENNReal.ofReal (6 * C * (t / s) ^ 2) *
        ((Nat.factorial 2 : ENNReal) * J.degreeNorm κ s 0) := by
    refine le_trans ?_ (hq.trans (mul_le_mul_right (quadraticTrim_inputMass_at_scale_le J κ s) _))
    rw [jetRelativeMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq]
    apply ENNReal.tsum_le_tsum
    intro y
    change ‖(if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
      J.quadraticTrimCoefficient D k a y else 0)‖ₑ * _ ≤ _
    split_ifs
    · exact le_rfl
    · simp
  let weight (n : ℕ) (u : ℝ) := ENNReal.ofReal (b ^ (n + 2) * u ^ ((n + 2 : ℝ) / 2 - 2))
  rw [hJ]
  calc
    _ ≤ ∑' n : ℕ, weight n t * (((n + 2).factorial : ENNReal)⁻¹ * jetRelativeMass f κ t (n + 1)) :=
      JetKernel.ofRelative_normAt_le p f κ b t
    _ = weight 0 t * ((Nat.factorial 2 : ENNReal)⁻¹ * jetRelativeMass f κ t 1) := by
      apply tsum_eq_single 0
      intro n hn
      simp only [jetRelativeMass, hf (n + 1) (by omega), enorm_zero, zero_mul, tsum_zero, mul_zero]
    _ ≤ weight 0 t * ((Nat.factorial 2 : ENNReal)⁻¹ *
        (ENNReal.ofReal (6 * C * (t / s) ^ 2) * ((Nat.factorial 2 : ENNReal) * J.degreeNorm κ s 0))) :=
      mul_le_mul_right (mul_le_mul_right hrelative _) _
    _ = ENNReal.ofReal (6 * C * (t / s)) * (weight 0 s * J.degreeNorm κ s 0) := by
      have hva : ((Nat.factorial 2 : ENNReal)⁻¹ * (Nat.factorial 2 : ENNReal)) = 1 :=
        ENNReal.inv_mul_cancel (by norm_num) (by simp)
      rw [show (Nat.factorial 2 : ENNReal)⁻¹ *
          (ENNReal.ofReal (6 * C * (t / s) ^ 2) * ((Nat.factorial 2 : ENNReal) * J.degreeNorm κ s 0)) =
          ENNReal.ofReal (6 * C * (t / s) ^ 2) *
            (((Nat.factorial 2 : ENNReal)⁻¹ * (Nat.factorial 2 : ENNReal)) * J.degreeNorm κ s 0)
          by ac_rfl, hva, one_mul]
      unfold weight
      norm_num only [Nat.zero_add, Nat.cast_zero, zero_add, show (2 : ℝ) / 2 - 2 = -1 by norm_num,
        Real.rpow_neg_one]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [ht.ne', hs.ne']
    _ ≤ _ := mul_le_mul_right (ENNReal.le_tsum (f := fun n => weight n s * J.degreeNorm κ s n) 0) _

/-- The entire slope correction to the fixed sine remainder is
bounded uniformly in the output scale. It costs the sum of the
absolute slope readouts, with a factor of the scale ratio. -/
theorem sineSlope_trim_finSum_joinedNormAt_gap_le [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ (p : Fin 2 → ℝ × ℝ) (s b : ℝ), 0 < s → 0 < b →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → infraredScale D k ≤ s / 2 →
        ∀ v : Fin 2 → Fin 2 → ℂ,
        let t := infraredScale D k
        let F := JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
          (sineSlope p wa.1 wa.2).smul (v wa.1 wa.2))
        wickJoinedNormAt (F.trim D k) κ b t ≤
          ENNReal.ofReal (C * (t / s) * ∑ wa : Fin 2 × Fin 2, ‖v wa.1 wa.2‖) := by
  obtain ⟨c, hc, hbound⟩ := sineSlope_trim_normAt_gap_le
  refine ⟨c, hc, fun κ hκ hκc p s b hs hb => ?_⟩
  obtain ⟨L, hL, hbound⟩ := hbound κ hκ hκc
  let I := Fin 2 × Fin 2
  let J (wa : I) := sineSlope p wa.1 wa.2
  let a (wa : I) := ((J wa).normAt κ b s).toReal
  let B := 1 + ∑ wa, a wa
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  refine ⟨L * B, mul_pos hL hB, ?_⟩
  intro D k hd hgap v t F
  let A (wa : I) := (J wa).smul (v wa.1 wa.2)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hJ (wa : I) : (J wa).normAt κ b s < ⊤ := sineSlope_finiteAt p wa.1 wa.2 κ b s
  have hA : (∑' wa, (A wa).normAt κ b s) < ⊤ := by
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro wa _
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hJ wa)
  have htsum (K : I → JetKernel p) : JetKernel.tsum K = JetKernel.finSum K := by
    apply JetKernel.ext_value
    funext n α x
    simp only [JetKernel.tsum, JetKernel.finSum, tsum_fintype]
  have he : F.trim D k = JetKernel.finSum (fun wa => ((J wa).trim D k).smul (v wa.1 wa.2)) := by
    change (JetKernel.finSum A).trim D k = _
    rw [← htsum A, JetKernel.trim_tsum_of_sum_normAt_lt_top A κ b s hκ hb hs hA D k hd, htsum]
    congr 1
    funext wa
    exact JetKernel.trim_smul (J wa) (v wa.1 wa.2) D k
  have hz n (hn : 4 < n) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      (F.trim D k).value n α x = 0 := by
    rw [he]
    change (∑ wa : I, v wa.1 wa.2 * ((J wa).trim D k).value n α x) = 0
    apply Finset.sum_eq_zero
    intro wa _
    rw [JetKernel.trim_value_of_degree_ne _ _ _ _ (by omega) (by omega),
      sineSlope_value_eq_zero_of_ne_two p wa.1 wa.2 (by omega) α x, mul_zero]
  have ha (wa : I) : (J wa).normAt κ b s ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (hJ wa).ne]
    apply ENNReal.ofReal_le_ofReal
    change a wa ≤ B
    exact (Finset.single_le_sum (f := a) (fun _ _ => ENNReal.toReal_nonneg)
      (Finset.mem_univ wa)).trans (by dsimp only [B]; linarith)
  have hLt : 0 ≤ L * (t / s) := by positivity
  calc
    _ ≤ (F.trim D k).normAt κ b t :=
      wickJoinedNormAt_le_normAt_of_degree_le_four _ κ b t ht.le hz
    _ ≤ ∑ wa : I, (((J wa).trim D k).smul (v wa.1 wa.2)).normAt κ b t := by
      rw [he]
      exact JetKernel.finSum_normAt_le _ κ b t ht.le
    _ ≤ ∑ wa : I, ENNReal.ofReal (L * B * (t / s) * ‖v wa.1 wa.2‖) := by
      apply Finset.sum_le_sum
      intro wa _
      rw [JetKernel.smul_normAt]
      refine (mul_le_mul_right ((hbound D k hd s hs hgap p wa.1 wa.2 b hb.le).trans
        (mul_le_mul_right (ha wa) _)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hLt, ← ENNReal.ofReal_mul (norm_nonneg _)]
      congr 1
      ring
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun wa _ => by positivity), ← Finset.mul_sum]

/-- The fixed sine remainder is controlled by its ordinary fixed
trim and the absolute dimensionless slopes of the same untrimmed
kernel. The sine correction retains the full gap factor in the joined
spatial norm. -/
theorem KernelChart.sineRem_joinedNormAt_le_trim_add_slopes_of_finiteAt
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∀ s b : ℝ, 0 < s → 1 ≤ b →
      ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ),
        @JetSamplingKernel.Valid D.sampler D.shell k → infraredScale D.shell k ≤ s / 2 →
        ∀ K : JetKernel D.p,
        let t := infraredScale D.shell k
        K.FiniteAt κ b t →
        wickJoinedNormAt (D.rem k K) κ b t ≤
          wickJoinedNormAt (@JetKernel.trim D.sampler D.p K D.shell k) κ b t +
          ENNReal.ofReal (C * (t / s) *
            ∑ wa : Fin 2 × Fin 2, ‖(K.localReadout t).slope wa.1 wa.2‖) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨c, hc, hh⟩ := sineSlope_trim_finSum_joinedNormAt_gap_le
  refine ⟨c, hc, fun κ hκ hκc s b hs hb => ?_⟩
  obtain ⟨C, hC, hh⟩ := hh κ hκ hκc D.p s b hs (zero_lt_one.trans_le hb)
  refine ⟨C, hC, ?_⟩
  intro k hvalid hgap K t hK
  let P := JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
    (sineSlope D.p wa.1 wa.2).smul ((K.localReadout t).slope wa.1 wa.2))
  have he : D.rem k K = (K.trim D.shell k).add ((P.trim D.shell k).smul (-1)) :=
    D.sineRem_eq_trim_sub_sineSlopes hD k K hκ hb hK hvalid
  rw [he]
  refine (wickJoinedNormAt_add_le _ _ κ b t).trans (add_le_add le_rfl ?_)
  rw [wickJoinedNormAt_neg]
  exact hh D.shell k hvalid hgap (K.localReadout t).slope

end TiltedIsing.Impl.RG.Packet3
