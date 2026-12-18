-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineBranchChild
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchComponent

import Mathlib.Tactic

/-! # Positive bounds before the trim for independent sine components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem wickSineCompleteCoefficient_eq_zero_of_input_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p) (s : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (hzero : ∀ x : Fin (q + q + (n + 1)) → Pt,
      jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i)) = 0) :
    wickSineCompleteCoefficient d h g s mask K α = 0 := by
  funext x
  unfold wickSineCompleteCoefficient
  calc
    _ = ∑' _ : Fin (q + q) → JetLeg × Pt, (0 : ℂ) := by
      apply tsum_congr
      intro u
      let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
      change (if (fun i => (z i).1) = α then wickSineCompleteRow d h g s mask K z else 0) = 0
      split_ifs with hz
      · have he : z = fun i => (α i, (z i).2) :=
          funext fun i => Prod.ext (congrFun hz i) rfl
        have hprod := hzero (fun i => (z i).2)
        rw [← he] at hprod
        rw [wickSineCompleteRow, hprod, zero_mul]
      · rfl
    _ = _ := by simp

/-- Bound the actual coefficient at one complete label by the product of charged child slices. -/
theorem sineBranchChild_historyMass_le_of_finiteAt [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : InfraredShellData) (j : ℕ),
        JetSamplingKernel.Valid D (j + 1) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
          {s c₁ cΓ radius b : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (hS : S.HasDisplacementBound radius) (hr : 0 ≤ radius)
          (hs : s = infraredScale D j) (hb : 0 < b),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (X : Fin (r + 1) → SineBranchChild p) (hX : ∀ i, (X i).FiniteAt κ b s)
            (α : Fin (q + q + (n + 1)) → JetLeg),
        let K i := (X i).kernel
        let active i := (X i).isSlope
        let word i := fun k => α ((d.words i).get k)
        let N i := if mask i (word i) then (X i).labelBudget κ s (word i) else 0
        let B := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          (∏ i, if active i then radius else 1) * ∏ i, N i
        let coef := wickSineCompleteCoefficient d h g s mask K α
        wickSineCompleteRetainedMass κ s coef ≤ ENNReal.ofReal B := by
  obtain ⟨cap, hcap, hbound⟩ := wickHistory_sine_fixedTrimMass_le_of_primitiveRows
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨_, _, hbound⟩ := hbound κ hκ hκcap
  intro D j hvalid p g s c₁ cΓ radius b S hS hr hs hb hline r q n inst d hdeg h root pivot hpin
    mask X hX α K active word N B coef
  let A (x : Fin (q + q + (n + 1)) → Pt) :=
    jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i))
  by_cases hzero : ∀ x, A x = 0
  · have hc : coef = 0 := wickSineCompleteCoefficient_eq_zero_of_input_zero d h g s mask K α hzero
    simp [hc, wickSineCompleteRetainedMass]
  · have hmask (i : Fin (r + 1)) : mask i (word i) := by
      by_contra hi
      apply hzero
      intro x
      unfold A jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right hi
    obtain ⟨x, hx⟩ := not_forall.mp hzero
    obtain ⟨L, hL⟩ := sineBranchChild_orient_of_ne_zero d h mask X s α x hx
    have hactive i : (L i).isSome = active i := by
      have he := congrArg Option.isSome (hL i).1
      rw [Option.isSome_map] at he
      refine he.trans ?_
      change (X i).slope.isSome = (X i).isSlope
      cases X i <;> rfl
    have hfin i : (K i).FiniteAt κ b s := (X i).kernel_finiteAt hκ.le S.scale_pos (hX i)
    have hchild i := sineBranchChild_centeredMass_of_finiteAt d mask X i κ b s hb S.scale_pos
      (hX i) (pivot i) (hdeg i) (L i) α (hL i).1 (fun leaf he => ((hL i).2 leaf he).2)
    exact (hbound D j 0 hvalid S hS hr hs d h root pivot hpin mask K active α N
      0 (fun _ => 1) (fun _ => by simp) b hb hfin hdeg L hactive
      (fun i leaf he => ((hL i).2 leaf he).1)
      (fun i leaf he => ((hL i).2 leaf he).2)
      (fun i j => hline _ _ _ _)
      (fun i => (hchild i).1) (fun i => by
        unfold N
        rw [ite_eq_left (hmask i)]
        exact (hchild i).2)).1

/-- Sum the complete labels and compatible histories without adding a label multiplicity. -/
theorem sineBranchChild_completeLabelSum_le_of_finiteAt [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : InfraredShellData) (j : ℕ),
        JetSamplingKernel.Valid D (j + 1) →
        ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
          {s c₁ cΓ radius b : ℝ}
          (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          (hS : S.HasDisplacementBound radius) (hr : 0 ≤ radius)
          (hs : s = infraredScale D j) (hb : 0 < b),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance g.value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (X : Fin (r + 1) → SineBranchChild p) (hX : ∀ i, (X i).FiniteAt κ b s),
        let K i := (X i).kernel
        let A (i : Fin (r + 1)) (word : Fin (d.words i).length → JetLeg) :=
          if mask i word then (X i).chargedSlice κ s radius word else 0
        let C₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
        let G (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (α : Fin (q + q + (n + 1)) → JetLeg) :=
          wickSineCompleteRetainedMass κ s (wickSineCompleteCoefficient d h g s mask K α)
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        (∑ h, ∑ α, G h α) ≤ ENNReal.ofReal (N * (C₀ * ∏ i, ∑ word, A i word)) := by
  obtain ⟨cap, hcap, hbound⟩ := sineBranchChild_historyMass_le_of_finiteAt
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  have hbound := hbound κ hκ hκcap
  intro D j hvalid p g s c₁ cΓ radius b S hS hr hs hb hline r q n inst d hdeg root pivot hpin
    mask X hX K A C₀ G N
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    exact mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
      (pow_nonneg (div_nonneg S.line_pos.le S.scale_pos.le) _)
  have hA i word : 0 ≤ A i word := by
    dsimp only [A]
    split_ifs
    · exact (X i).chargedSlice_nonneg κ s radius hr word
    · exact le_rfl
  have hsumHist (Q : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex → ENNReal)
      (J : ℝ) (hJ : 0 ≤ J) (hQ : ∀ h, Q h ≤ ENNReal.ofReal J) :
      (∑ h, Q h) ≤ ENNReal.ofReal (N * J) := by
    calc
      _ ≤ ∑ _h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
          ENNReal.ofReal J := Finset.sum_le_sum (fun h _ => hQ h)
      _ = ENNReal.ofReal ((Nat.card
          (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) : ℝ) * J) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hJ)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by
          dsimp only [N]
          exact_mod_cast jetKernelOneStep_wick_histories_card_le d.blackVertex d.whiteVertex) hJ)
  have hprod : 0 ≤ ∏ i, ∑ word, A i word :=
    Finset.prod_nonneg (fun i _ => Finset.sum_nonneg (fun word _ => hA i word))
  apply hsumHist (fun h => ∑ α, G h α) _ (mul_nonneg hC₀ hprod)
  intro h
  calc
    _ ≤ ∑ α : Fin (q + q + (n + 1)) → JetLeg,
        ENNReal.ofReal (C₀ * ∏ i, A i (fun l => α ((d.words i).get l))) := by
      apply Finset.sum_le_sum
      intro α _
      refine (hbound D j hvalid S hS hr hs hb hline d hdeg h root pivot hpin
        mask X hX α).trans_eq ?_
      congr 1
      dsimp only [A, C₀]
      simp only [SineBranchChild.chargedSlice, ← Finset.prod_mul_distrib, mul_assoc]
      congr 1
      apply congrArg (fun x : ℝ => (c₁ / s) ^ r * x)
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> simp
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
        mul_nonneg hC₀ (Finset.prod_nonneg (fun i _ => hA i _)))]
      rw [← Finset.mul_sum, wickCompleteLabels_sum_product]

end TiltedIsing.Impl.RG.Packet3
