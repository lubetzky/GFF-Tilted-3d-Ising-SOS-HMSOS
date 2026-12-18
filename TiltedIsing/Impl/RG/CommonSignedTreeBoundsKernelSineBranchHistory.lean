-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickConvergence
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFixedTrimRows
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickTrimTransport

import Mathlib.Tactic

/-! # Positive fixed-trim mass on an individual compatible history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Retain the actual compatible history index until the canonical
assignment count is applied. The signed complete-label coefficient is
summed over each displacement fibre before its norm is used. -/
theorem wickHistory_sine_fixedTrimMass_le_of_primitiveRows [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j gap : ℕ),
        JetSamplingKernel.Valid D (j + (gap + 1)) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {s c₁ cΓ R : ℝ}
            (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (hS : S.HasDisplacementBound R) (hR : 0 ≤ R)
            (hs : s = infraredScale D j) {r q n : ℕ}
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (K : Fin (r + 1) → JetKernel p) (active : Fin (r + 1) → Bool)
            (α : Fin (q + q + (n + 1)) → JetLeg) (N : Fin (r + 1) → ℝ)
            (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss)
            (b : ℝ) (hb : 0 < b) (hfin : ∀ i, (K i).FiniteAt κ b s)
            (hdeg : ∀ i, 2 ≤ (d.words i).length)
            (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i)),
          (∀ i, (L i).isSome = active i) →
          (∀ i leaf, L i = some leaf →
            K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
          (∀ i leaf, L i = some leaf →
            (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
              jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
          let C₁ (i : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q i)
          let C₂ (j : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q j)
          let a i := wickSineAxis L (C₁ i)
          let b' j := wickSineAxis L (C₂ j)
          let f i := (a i).elim 1 (fun _ => R) * s ^ (α (C₁ i)).2.order
          let f' j := (b' j).elim 1 (fun _ => R) * s ^ (α (C₂ j)).2.order
          (∀ i j,
            let G (x : Pt) := ‖sineWickCovariance g.value (a i) (b' j)
                (α (C₁ i), x) (α (C₂ j), 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) * f i * f' j) →
          let mask' := wickCompleteLabelMask d mask α
          let P := wickSinePivot L pivot
          let B i := wickSineCenteredInput s mask' K (L i) (pivot i)
          let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun u => (y.val u).2))) * ‖B i y‖
          (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
        let k := j + (gap + 1)
        let t := infraredScale D k
        let a₀ : Fin (n + 1) → JetLeg := α ∘ Fin.natAdd (q + q)
        let order := jetWordOrder a₀
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let B₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          (∏ i, if active i then R else 1) * ∏ i, N i
        let coef := wickSineCompleteCoefficient d h g s mask K α
        wickSineCompleteRetainedMass κ s coef ≤ ENNReal.ofReal B₀ ∧
        ENNReal.ofReal (E * (t / s) ^ order) *
          ((if jetIrrelevantWord a₀ then wickSineCompleteRetainedMass κ t coef else 0) +
            ∑ u ∈ wickSineTrimBranches a₀, wickSineCompleteSampleMass D k κ coef u.1 u.2) ≤
          ENNReal.ofReal ((1 + C * (wickSineTrimBranches a₀).card) * B₀ *
            shortMemoryVertexDecay loss (n + 1) gap) := by
  obtain ⟨cap, hcap, hsample⟩ := wickHistory_sineFibre_sampledMass_le_of_rows
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hsample⟩ := hsample κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j gap hvalid p g s c₁ cΓ R S hS hR hs r q n d h root pivot hpin mask K active α N
    loss ζ hζ b hb hfin hdeg L hactive hK hα C₁ C₂ a b' f f' hline mask' P B A hAs hN k t a₀ order E B₀ coef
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
  have hr i : (L i).elim 1 (fun _ => R) = if active i then R else 1 := by
    rw [← hactive i]
    cases L i <;> rfl
  have hco := wickHistory_sineCoefficient_trimMass_le_of_summable D k κ s d h g mask K L
    root pivot hpin α hK hα
    (wickSineCompleteRow_summable_of_finiteAt d h S mask K hκ.le hb hfin hdeg root
      P (wickSinePivot_get_of_retained d L pivot root 0 hpin))
  have hret := wickHistory_sineFibre_retainedMass_le_of_rows S hS hκ.le hR ht.le hts
    d h mask' K L root pivot hpin α N hK hα hline hAs hN
  rw [wickSineLabelledRetainedMass_eq_completeLabelMask] at hco
  have hret' : wickSineCompleteRetainedMass κ t coef ≤ ENNReal.ofReal B₀ :=
    hco.1.trans (by simpa only [hr] using hret)
  have hco_in := (wickHistory_sineCoefficient_trimMass_le_of_summable D j κ s d h g mask K L
    root pivot hpin α hK hα
    (wickSineCompleteRow_summable_of_finiteAt d h S mask K hκ.le hb hfin hdeg root
      P (wickSinePivot_get_of_retained d L pivot root 0 hpin))).1
  rw [← hs, wickSineLabelledRetainedMass_eq_completeLabelMask] at hco_in
  have hret_in := wickHistory_sineFibre_retainedMass_le_of_rows S hS hκ.le hR
    S.scale_pos.le le_rfl d h mask' K L root pivot hpin α N hK hα hline hAs hN
  refine ⟨hco_in.trans (by simpa only [hr] using hret_in), ?_⟩
  let decay := shortMemoryVertexDecay loss (n + 1) gap
  have hscale (m : ℕ) (hm : shortMemoryLocalizationGain (n + 1) ≤ m + order) :
      E * (t / s) ^ (m + order) ≤ decay := by
    rw [hratio]
    exact wickSample_localDecay_le _ _ m order loss hm ζ hζ
  have hB₀ : 0 ≤ B₀ := by
    dsimp only [B₀]
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
      (pow_nonneg (div_nonneg S.line_pos.le S.scale_pos.le) _))
      (Finset.prod_nonneg (fun i _ => by split_ifs <;> positivity)))
      (Finset.prod_nonneg (fun i _ => (tsum_nonneg (fun _ => by dsimp [A]; positivity)).trans (hN i)))
  have hE : 0 ≤ E * (t / s) ^ order :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _))
      (pow_nonneg (div_nonneg ht.le S.scale_pos.le) _)
  have hretBound :
      ENNReal.ofReal (E * (t / s) ^ order) *
          (if jetIrrelevantWord a₀ then wickSineCompleteRetainedMass κ t coef else 0) ≤
        ENNReal.ofReal (B₀ * decay) := by
    split_ifs with ha
    · refine (mul_le_mul_right hret' _).trans ?_
      rw [← ENNReal.ofReal_mul hE, mul_comm _ B₀]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by
          simpa only [zero_add] using hscale 0 (by simpa only [zero_add] using wickSineTrim_retainedOrder ha))
          hB₀)
    · simp
  have hsampleBound (u : Fin (n + 1) × JetMultiIndex) (hu : u ∈ wickSineTrimBranches a₀) :
      ENNReal.ofReal (E * (t / s) ^ order) * wickSineCompleteSampleMass D k κ coef u.1 u.2 ≤
        ENNReal.ofReal (C * (B₀ * decay)) := by
    obtain ⟨hn, hgain⟩ := wickSineTrimBranches_order hu
    have hm := hco.2 u.1 u.2
    rw [wickSineLabelledSampleMass_eq_completeLabelMask] at hm
    have hsamp := hsample D k hvalid S hS hR hgap hn
      d h mask' K L root pivot hpin α N u.1 u.2 hK hα hline hAs hN
    have hm' : wickSineCompleteSampleMass D k κ coef u.1 u.2 ≤
        ENNReal.ofReal (C * (t / s) ^ u.2.order * B₀) :=
      hm.trans (by simpa only [hr] using hsamp)
    refine (mul_le_mul_right hm' _).trans ?_
    rw [← ENNReal.ofReal_mul hE]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (C * B₀) * (E * (t / s) ^ (u.2.order + order)) := by rw [pow_add]; ring
      _ ≤ (C * B₀) * decay := mul_le_mul_of_nonneg_left (hscale _ hgain) (mul_nonneg hC.le hB₀)
      _ = _ := mul_assoc _ _ _
  rw [mul_add, Finset.mul_sum]
  refine (add_le_add hretBound (Finset.sum_le_sum hsampleBound)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hd : 0 ≤ decay := by unfold decay shortMemoryVertexDecay; positivity
  rw [← ENNReal.ofReal_add (mul_nonneg hB₀ hd) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
