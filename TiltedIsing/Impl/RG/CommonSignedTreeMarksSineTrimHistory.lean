-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineTrimTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFixedTrimRows

import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineFibreTrimBounds
import Mathlib.Tactic

/-! # The fixed-trim mass of a complete labelled history with one mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The same fixed trim as for the ordinary complete coefficient,
with a separate modulus for each original covariance occurrence.
The degree reserve can be removed after summing the mark choices. -/
@[expose] noncomputable def wickSineMarkedFixedTrimMass [JetSamplingKernel]
    {O : Type} [Fintype O] {n : ℕ}
    (D : InfraredShellData) (k : ℕ) (κ : ℝ)
    (J : Fin (n + 1) → JetLeg) (e : ENNReal) (F : O → RGAnchoredPositionTuple n → ℂ) : ENNReal :=
  (if jetIrrelevantWord J then
    ∑ o, e * wickSineCompleteRetainedMass κ (infraredScale D k) (F o) else 0) +
  ∑ u ∈ wickSineTrimBranches J, ∑ o, e * wickSineCompleteSampleMass D k κ (F o) u.1 u.2

private theorem wickSineMarkedFixedTrimMass_engineering_le [JetSamplingKernel]
    {O : Type} [Fintype O] {n : ℕ}
    (D : InfraredShellData) (j gap : ℕ) (κ C B loss : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (J : Fin (n + 1) → JetLeg) (e : ENNReal) (F : O → RGAnchoredPositionTuple n → ℂ)
    (ζ : Fin (gap + 1) → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss) :
    let k := j + (gap + 1)
    let t := infraredScale D k
    let s := infraredScale D j
    let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
      ‖(∏ i, ζ i) ^ (n + 1)‖
    (∑ o, e * wickSineCompleteRetainedMass κ t (F o)) ≤ ENNReal.ofReal B →
    (∀ u ∈ wickSineTrimBranches J, (∑ o, e * wickSineCompleteSampleMass D k κ (F o) u.1 u.2) ≤
      ENNReal.ofReal (C * (t / s) ^ u.2.order * B)) →
    ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) * wickSineMarkedFixedTrimMass D k κ J e F ≤
      ENNReal.ofReal ((1 + C * (wickSineTrimBranches J).card) * B *
        shortMemoryVertexDecay loss (n + 1) gap) := by
  intro k t s E hr hs
  let order := jetWordOrder J
  let decay := shortMemoryVertexDecay loss (n + 1) gap
  have hq : 0 ≤ t / s := div_nonneg (div_nonneg D.dStar.property.le (by positivity))
    (div_nonneg D.dStar.property.le (by positivity))
  have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
  have hW := mul_nonneg hE (pow_nonneg hq order)
  have hdecay : 0 ≤ decay := Real.rpow_nonneg (by norm_num) _
  have hscale (m : ℕ) (hm : shortMemoryLocalizationGain (n + 1) ≤ m + order) :
      E * (t / s) ^ (m + order) ≤ decay := by
    rw [show t / s = (2 : ℝ) ^ (-((gap : ℝ) + 1)) from wickSample_gap_ratio D j gap]
    exact wickSample_localDecay_le _ _ m order loss hm ζ hζ
  let A := ENNReal.ofReal (B * decay)
  have hret : ENNReal.ofReal (E * (t / s) ^ order) *
      (if jetIrrelevantWord J then ∑ o, e * wickSineCompleteRetainedMass κ t (F o) else 0) ≤ A := by
    split_ifs with hJ
    · refine (mul_le_mul_right hr _).trans ?_
      rw [← ENNReal.ofReal_mul hW]
      apply ENNReal.ofReal_le_ofReal
      have hd := hscale 0 (by simpa only [zero_add] using wickSineTrim_retainedOrder hJ)
      rw [zero_add] at hd
      exact (mul_le_mul_of_nonneg_right hd hB).trans_eq (mul_comm _ _)
    · simp
  have hsample (u : Fin (n + 1) × JetMultiIndex) (hu : u ∈ wickSineTrimBranches J) :
      ENNReal.ofReal (E * (t / s) ^ order) *
        (∑ o, e * wickSineCompleteSampleMass D k κ (F o) u.1 u.2) ≤ ENNReal.ofReal C * A := by
    refine (mul_le_mul_right (hs u hu) _).trans ?_
    rw [← ENNReal.ofReal_mul hW, ← ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    have hd := hscale u.2.order (wickSineTrimBranches_order hu).2
    calc
      _ = (E * (t / s) ^ (u.2.order + order)) * (C * B) := by rw [pow_add]; ring
      _ ≤ decay * (C * B) := mul_le_mul_of_nonneg_right hd (mul_nonneg hC hB)
      _ = _ := by ring
  unfold wickSineMarkedFixedTrimMass
  rw [mul_add, Finset.mul_sum]
  refine (add_le_add hret (Finset.sum_le_sum hsample)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hB hdecay) (by positivity)]
  congr 1
  ring

/-- The positive mass of a complete label through the fixed trim,
from the original pinned marked Wick rows. The sampling gain and the
field rescaling are attached to the same outgoing occurrence word. -/
theorem wickHistory_sineMarkedFixedTrimMass_le_of_rows [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j gap : ℕ),
        JetSamplingKernel.Valid D (j + (gap + 1)) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {s c₁ cΓ R η b : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)),
        S.HasDisplacementBound R → T.HasDisplacementBound R → 0 < R → 0 < η →
        s = infraredScale D j → 0 < b →
        ∀ {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
          (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
          (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
          (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
          (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
          (α : Fin (q + q + (n + 1)) → JetLeg) (B : Fin (r + 1) → ℝ),
        (∀ i, (K i).FiniteAt κ b s) → (∀ i, 2 ≤ (d.words i).length) →
        (∀ i leaf, L i = some leaf →
          K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) →
        (∀ i leaf, L i = some leaf →
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let u (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => R) * s ^ l.2.order
        (∀ l m a b, Summable (F g.value l m a b) ∧
          (∑' x, F g.value l m a b x) ≤ (c₁ / s) * u l a * u m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * u l a * u m b) →
        let P := wickSinePivot L pivot
        let M i := wickSineCenteredInput s (wickCompleteLabelMask d mask α) K (L i) (pivot i)
        let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (P i)).2 = 0}) :=
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun l => (y.val l).2))) * ‖M i y‖
        (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ B i) →
        ∀ (loss : ℝ) (ζ : Fin (gap + 1) → ℂ), (∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss) →
        let k := j + (gap + 1)
        let t := infraredScale D k
        let J := α ∘ Fin.natAdd (q + q)
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let bound := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          (∏ i, (L i).elim 1 (fun _ => R)) * ∏ i, B i
        ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
          wickSineMarkedFixedTrimMass D k κ J (ENNReal.ofReal ((4 / 5 : ℝ) ^ q))
            (fun o => wickSineMarkedCompleteCoefficient d h g dg s o mask K α) ≤
          ENNReal.ofReal ((1 + C * (wickSineTrimBranches J).card) * bound *
            shortMemoryVertexDecay loss (n + 1) gap) := by
  obtain ⟨cap, hcap, trim⟩ := wickSineJetMarkedFibre_trimBranches_le_of_rows
  refine ⟨cap, hcap, fun κ hκ hc => ?_⟩
  obtain ⟨C, hC, trim⟩ := trim κ hκ hc
  refine ⟨C, hC, ?_⟩
  intro D j gap hvalid p g dg s c₁ cΓ R η b S T hS hT hR hη hs hb r q n d h root pivot hpin
    mask K L α B hfin hdeg hK hα F u hline hdline P M A hAs hAB loss ζ hζ k t J E bound
  have hgap : t ≤ s / 2 := by
    have hh : t / s ≤ 1 / 2 := by
      rw [hs, show t / infraredScale D j = _ from wickSample_gap_ratio D j gap, one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) gap])
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using (div_le_iff₀ S.scale_pos).mp hh
  have hB i : 0 ≤ B i := (tsum_nonneg (fun y => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) :
    0 ≤ ∑' y, A i y).trans (hAB i)
  have hbound : 0 ≤ bound := by
    dsimp only [bound]
    have hR' i : 0 ≤ (L i).elim (1 : ℝ) (fun _ => R) := by cases L i <;> simp [hR.le]
    positivity [S.scale_pos, S.line_pos, S.gram_pos,
      Finset.prod_nonneg (s := Finset.univ) (fun i _ => hR' i), Finset.prod_nonneg (s := Finset.univ) (fun i _ => hB i)]
  obtain ⟨hr, hsample⟩ := trim D k hvalid S T hS hT hR hη hgap d h root pivot hpin mask K L α q le_rfl
    B hK hα (fun _ _ => hline _ _ _ _) (fun _ _ => hdline _ _ _ _) hAs hAB
  obtain ⟨htr, hts⟩ := wickSineMarkedCoefficient_trimTransport_of_finiteAt D k κ d h S T mask K
    hκ.le hb hfin hdeg L root pivot hpin α hK hα (ENNReal.ofReal ((4 / 5 : ℝ) ^ q))
  have hret := htr.trans hr
  have hsamp (v : Fin (n + 1) × JetMultiIndex) (hv : v ∈ wickSineTrimBranches J) :=
    (hts v.1 v.2).trans (hsample (wickSineTrimBranches_order hv).1 v.1 v.2)
  have hbnd := wickSineMarkedFixedTrimMass_engineering_le D j gap κ C bound loss hC.le hbound
    J (ENNReal.ofReal ((4 / 5 : ℝ) ^ q))
    (fun o => wickSineMarkedCompleteCoefficient d h g dg (infraredScale D j) o mask K α) ζ hζ
  subst s
  exact hbnd hret hsamp

end TiltedIsing.Impl.RG.Packet3
