-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRetainedOccurrence
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialDecay

import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import Mathlib.Tactic

/-! # Fixed trim of complete sine component rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Sampler branches of the literal fixed trim at a given retained
word. The quadratic trim places its Taylor multi-index on leg two.
The quartic trim uses the nonanchor occurrences in their original order. -/
@[expose] noncomputable def wickSineTrimBranches {n : ℕ} (a : Fin n → JetLeg) :
    Finset (Fin n × JetMultiIndex) :=
  Finset.univ.filter fun u =>
    (n = 2 ∧ u.1.val = 1 ∧ jetWordOrder a < 2 ∧ u.2.order = 2 - jetWordOrder a) ∨
    (n = 4 ∧ u.1.val ≠ 0 ∧ jetWordOrder a = 0 ∧ u.2.order = 1)

/-- Every sampler branch pays the localization power with its Taylor
order and its pre-existing retained jet order. -/
theorem wickSineTrimBranches_order {n : ℕ} {a : Fin n → JetLeg}
    {u : Fin n × JetMultiIndex} (hu : u ∈ wickSineTrimBranches a) :
    n ≤ 4 ∧ shortMemoryLocalizationGain n ≤ u.2.order + jetWordOrder a := by
  simp only [wickSineTrimBranches, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases hu with ⟨rfl, _, ha, hu⟩ | ⟨rfl, _, ha, hu⟩
  · norm_num [shortMemoryLocalizationGain]
    omega
  · simp [shortMemoryLocalizationGain, ha, hu]

/-- Already irrelevant words pay the same power from their retained
jet labels alone. -/
theorem wickSineTrim_retainedOrder {n : ℕ} {a : Fin n → JetLeg}
    (ha : jetIrrelevantWord a) : shortMemoryLocalizationGain n ≤ jetWordOrder a := by
  unfold shortMemoryLocalizationGain
  split_ifs with h₂ h₄
  · exact ha.2.1 h₂
  · exact ha.2.2 h₄
  · exact Nat.zero_le _

/-- Sum all fixed-trim branches at a complete label and selected tree.
The retained and sampled terms use the same signed sine fibres and
the same occurrence normalization. This estimate is before summing
over complete colour and jet words and before the separate sine
readout correction. -/
theorem wickHistory_sineFibre_fixedTrimOccurrenceMass_le_of_rows [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j gap : ℕ),
        JetSamplingKernel.Valid D (j + (gap + 1)) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ R : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (hS : S.HasDisplacementBound R) (hR : 0 ≤ R)
            (hs : s = infraredScale D j) {r q n : ℕ}
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
            (hTq : T.val.toList.length ≤ q)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (K : Fin (r + 1) → JetKernel p) (active : Fin (r + 1) → Bool)
            (α : Fin (q + q + (n + 1)) → JetLeg) (N : Fin (r + 1) → ℝ)
            (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss),
          let F := compatibleContractionHistories T.val.toList d.blackVertex d.whiteVertex
          ∀ (L : (h : F) → (i : Fin (r + 1)) → Option (WickSineLeaf d i)),
          (∀ h i, (L h i).isSome = active i) →
          (∀ h i leaf, L h i = some leaf →
            K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
          (∀ h i leaf, L h i = some leaf →
            (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
              jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
          let C₁ (i : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q i)
          let C₂ (j : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q j)
          let a (h : F) i := wickSineAxis (L h) (C₁ i)
          let b (h : F) j := wickSineAxis (L h) (C₂ j)
          let f (h : F) i := (a h i).elim 1 (fun _ => R) * s ^ (α (C₁ i)).2.order
          let f' (h : F) j := (b h j).elim 1 (fun _ => R) * s ^ (α (C₂ j)).2.order
          (∀ h i j,
            let G (x : Pt) := ‖sineWickCovariance g.value (a h i) (b h j)
                (α (C₁ i), x) (α (C₂ j), 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) * f h i * f' h j) →
          let mask' := wickCompleteLabelMask d mask α
          let P h := wickSinePivot (L h) pivot
          let B h i := wickSineCenteredInput s mask' K (L h i) (pivot i)
          let A h i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P h i)).2 = 0}) :=
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun u => (y.val u).2))) * ‖B h i y‖
          (∀ h i, Summable (A h i)) → (∀ h i, ∑' y, A h i y ≤ N i) →
        let k := j + (gap + 1)
        let t := infraredScale D k
        let a₀ : Fin (n + 1) → JetLeg := α ∘ Fin.natAdd (q + q)
        let order := jetWordOrder a₀
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let fac := (Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
          ((r + 1).factorial : ℝ) /
          (((q + q + (n + 1)) - (T.val.toList.length + T.val.toList.length)).factorial : ℝ)
        let B₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          (∏ i, if active i then R else 1) * ∏ i, N i
        let W := ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
          (((n + 1).factorial : ℝ) * ((r + 1).factorial : ℝ)))
        let retained := ∑ h : F, W *
          wickSineLabelledRetainedMass κ s t d ⟨T, h⟩ g mask K (L h) root pivot hpin α
        let sampled (u : Fin (n + 1) × JetMultiIndex) := ∑ h : F, W *
          wickSineLabelledSampleMass D k κ s d ⟨T, h⟩ g mask K (L h) root pivot hpin α u.1 u.2
        ENNReal.ofReal (E * (t / s) ^ order) *
          ((if jetIrrelevantWord a₀ then retained else 0) +
            ∑ u ∈ wickSineTrimBranches a₀, sampled u) ≤
          ENNReal.ofReal ((1 + C * (wickSineTrimBranches a₀).card) * fac * B₀ *
            shortMemoryVertexDecay loss (n + 1) gap) := by
  obtain ⟨c, hc, hsample⟩ := wickHistory_sineFibre_sampledOccurrenceMass_le_of_rows
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hsample κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro D j gap hvalid p g s c₁ cΓ R S hS hR hs r q n d T hTq root pivot hpin mask K active α N
    loss ζ hζ F L hactive hK hα C₁ C₂ a b f f' hline mask' P B A hAs hN k t a₀ order E fac B₀ W
    retained sampled
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hratio : t / s = (2 : ℝ) ^ (-((gap : ℝ) + 1)) := by
    rw [hs]
    exact wickSample_gap_ratio D j gap
  have hgap : t ≤ s / 2 := by
    have hhalf : t / s ≤ 1 / 2 := by
      rw [hratio, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) gap])
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_le_iff₀ S.scale_pos).mp hhalf
  have hts : t ≤ s := hgap.trans (by linarith [S.scale_pos])
  have hretained : retained ≤ ENNReal.ofReal (fac * B₀) :=
    wickHistory_sineFibre_retainedOccurrenceMass_le_of_rows S hS hκ.le hR ht.le hts
      d T hTq root pivot hpin mask K active α N L hactive hK hα hline hAs hN
  have hfac : 0 ≤ fac := by dsimp only [fac]; positivity
  by_cases hF : Nonempty F
  · let h : F := Classical.choice hF
    have hN₀ i : 0 ≤ N i := (tsum_nonneg (fun y => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) :
      0 ≤ ∑' y, A h i y).trans (hN h i)
    have hB₀ : 0 ≤ B₀ := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
          (pow_nonneg (div_nonneg S.line_pos.le S.scale_pos.le) _))
          (Finset.prod_nonneg (fun i _ => by split_ifs <;> positivity)))
        (Finset.prod_nonneg (fun i _ => hN₀ i))
    let decay := shortMemoryVertexDecay loss (n + 1) gap
    have hdecay : 0 ≤ decay := Real.rpow_nonneg (by norm_num) _
    have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
    have hscale (m : ℕ) (hm : shortMemoryLocalizationGain (n + 1) ≤ m + order) :
        E * (t / s) ^ (m + order) ≤ decay := by
      rw [hratio]
      exact wickSample_localDecay_le _ _ m order loss hm ζ hζ
    let D₀ := ENNReal.ofReal (fac * B₀ * decay)
    have hR' : ENNReal.ofReal (E * (t / s) ^ order) *
        (if jetIrrelevantWord a₀ then retained else 0) ≤ D₀ := by
      split_ifs with ha
      · refine (mul_le_mul_right hretained _).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hE (pow_nonneg (div_nonneg ht.le S.scale_pos.le) _))]
        apply ENNReal.ofReal_le_ofReal
        have hh := hscale 0 (by simpa using wickSineTrim_retainedOrder ha)
        rw [zero_add] at hh
        exact (mul_le_mul_of_nonneg_right hh (mul_nonneg hfac hB₀)).trans_eq (mul_comm _ _)
      · rw [mul_zero]
        exact bot_le
    have hS' (u : Fin (n + 1) × JetMultiIndex) (hu : u ∈ wickSineTrimBranches a₀) :
        ENNReal.ofReal (E * (t / s) ^ order) * sampled u ≤ ENNReal.ofReal C * D₀ := by
      obtain ⟨hn, hgain⟩ := wickSineTrimBranches_order hu
      have hh := hsample D k hvalid S hS hR hgap hn d T hTq root pivot hpin mask K active α N
        u.1 u.2 L hactive hK hα hline hAs hN
      refine (mul_le_mul_right hh _).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hE (pow_nonneg (div_nonneg ht.le S.scale_pos.le) _)),
        ← ENNReal.ofReal_mul hC.le]
      apply ENNReal.ofReal_le_ofReal
      change E * (t / s) ^ order * (fac * (C * (t / s) ^ u.2.order * B₀)) ≤
        C * (fac * B₀ * decay)
      calc
        _ = (E * (t / s) ^ (u.2.order + order)) * (C * (fac * B₀)) := by rw [pow_add]; ring
        _ ≤ decay * (C * (fac * B₀)) := mul_le_mul_of_nonneg_right (hscale _ hgain) (by positivity)
        _ = _ := by ring
    rw [mul_add, Finset.mul_sum]
    refine (add_le_add hR' (Finset.sum_le_sum hS')).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    let M := ((wickSineTrimBranches a₀).card : ℝ)
    have hM : 0 ≤ M := Nat.cast_nonneg _
    have he : ((wickSineTrimBranches a₀).card : ENNReal) = ENNReal.ofReal M :=
      (ENNReal.ofReal_natCast _).symm
    rw [he, ← mul_assoc, ← ENNReal.ofReal_mul hM]
    change ENNReal.ofReal (fac * B₀ * decay) +
      ENNReal.ofReal (M * C) * ENNReal.ofReal (fac * B₀ * decay) = _
    rw [← ENNReal.ofReal_mul (mul_nonneg hM hC.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    change fac * B₀ * decay + M * C * (fac * B₀ * decay) =
      (1 + C * M) * fac * B₀ * decay
    ring
  · haveI : IsEmpty F := not_nonempty_iff.mp hF
    simp [retained, sampled]

end TiltedIsing.Impl.RG.Packet3
