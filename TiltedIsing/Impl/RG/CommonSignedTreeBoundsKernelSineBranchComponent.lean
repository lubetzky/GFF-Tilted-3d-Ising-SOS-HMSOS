-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressContraction
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelSum

import Mathlib.Tactic

/-! # Actual branching components on compatible histories -/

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

/-- The one-history positive bound on the actual address components.
Each child slice retains its color mask, so the later canonical color
sum charges each permitted complete label once. -/
theorem KernelChart.sineComponent_historyMass_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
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
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (α : Fin (q + q + (n + 1)) → JetLeg)
            (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (_hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss),
        let k := j + 1 + (gap + 1)
        let t := infraredScale D.shell k
        let J : Fin (n + 1) → JetLeg := α ∘ Fin.natAdd (q + q)
        let K i := D.sineInputComponent H R (a i) (u i)
        let active i := (D.sineInputSlopeComponent H R (a i) (u i)).isSome
        let word i := fun k => α ((d.words i).get k)
        let N i := if mask i (word i) then D.sineComponentLabelBudget H R (a i) (u i) κ s (word i) else 0
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let B := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
          (∏ i, if active i then radius else 1) * ∏ i, N i
        let coef := wickSineCompleteCoefficient d h (D.oldUnitPair H) s mask K α
        wickSineCompleteRetainedMass κ s coef ≤ ENNReal.ofReal B ∧
        ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
          ((if jetIrrelevantWord J then wickSineCompleteRetainedMass κ t coef else 0) +
            ∑ v ∈ wickSineTrimBranches J, wickSineCompleteSampleMass D.shell k κ coef v.1 v.2) ≤
          ENNReal.ofReal ((1 + C * (wickSineTrimBranches J).card) * B *
            shortMemoryVertexDecay loss (n + 1) gap) := by
  obtain ⟨cap, hcap, hbound⟩ := wickHistory_sine_fixedTrimMass_le_of_primitiveRows
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R gap hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r q n _ d hdeg h root pivot hpin
    mask a u α loss ζ hζ k t J K active word N E B coef
  let A (x : Fin (q + q + (n + 1)) → Pt) :=
    jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i))
  by_cases hzero : ∀ x, A x = 0
  · have hc : coef = 0 := wickSineCompleteCoefficient_eq_zero_of_input_zero d h _ s mask K α hzero
    simp [hc, wickSineCompleteRetainedMass, wickSineCompleteSampleMass]
  · have hmask (i : Fin (r + 1)) : mask i (word i) := by
      by_contra hi
      apply hzero
      intro x
      unfold A jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right hi
    obtain ⟨L, hL⟩ := (D.sineLeaves_or_zero_of_componentLabels H R d h mask a u s α).resolve_left hzero
    have hactive i : (L i).isSome = active i := by
      have he := congrArg Option.isSome (hL i).1
      simpa only [Option.isSome_map, active] using he
    have hfin i : (K i).FiniteAt κ b s :=
      D.sineInputComponent_finiteAt_of_joined H R κ b s hκ.le S.scale_pos hR (a i) (u i)
    have hchild i := D.sineComponentLabelBudget_centered_of_joined H R κ b s hb S.scale_pos hR
      d mask i a u (pivot i) (hdeg i) (L i) α (hL i).1
      (fun leaf he => ((hL i).2 leaf he).2.1)
    exact hbound D.shell (j + 1) gap hvalid S hS hr hs d h root pivot hpin
      mask K active α N loss ζ hζ b hb hfin hdeg L hactive
      (fun i leaf he => ((hL i).2 leaf he).1)
      (fun i leaf he => ((hL i).2 leaf he).2.1)
      (fun i j => hline _ _ _ _)
      (fun i => (hchild i).1) (fun i => by
        unfold N
        rw [ite_eq_left (hmask i)]
        exact (hchild i).2)

/-- The complete-label sum has one product of disjoint child budgets
per actual compatible history. The assignment count bounds
their multiplicity without an additional tree or color factor. -/
theorem KernelChart.sineComponent_completeLabelSum_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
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
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (loss : ℝ) (ζ : Fin (gap + 1) → ℂ) (_hζ : ∀ i, ‖ζ i‖ ≤ (2 : ℝ) ^ loss),
        let k := j + 1 + (gap + 1)
        let t := infraredScale D.shell k
        let K i := D.sineInputComponent H R (a i) (u i)
        let A (i : Fin (r + 1)) (word : Fin (d.words i).length → JetLeg) :=
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let C₀ := (cΓ * s) ^ (q - r) * (c₁ / s) ^ r
        let F (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (α : Fin (q + q + (n + 1)) → JetLeg) :=
          let J := α ∘ Fin.natAdd (q + q)
          let coef := wickSineCompleteCoefficient d h (D.oldUnitPair H) s mask K α
          ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
            ((if jetIrrelevantWord J then wickSineCompleteRetainedMass κ t coef else 0) +
              ∑ v ∈ wickSineTrimBranches J, wickSineCompleteSampleMass D.shell k κ coef v.1 v.2)
        let G (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (α : Fin (q + q + (n + 1)) → JetLeg) :=
          wickSineCompleteRetainedMass κ s (wickSineCompleteCoefficient d h (D.oldUnitPair H) s mask K α)
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        (∑ h, ∑ α, G h α) ≤ ENNReal.ofReal (N * (C₀ * ∏ i, ∑ word, A i word)) ∧
        (∑ h, ∑ α, F h α) ≤ ENNReal.ofReal
          (N *
            ((1 + C * (4 * Fintype.card JetMultiIndex : ℕ)) *
              (C₀ * shortMemoryVertexDecay loss (n + 1) gap) * ∏ i, ∑ word, A i word)) := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_historyMass_le_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R gap hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r q n _ d hdeg root pivot hpin
    mask a u loss ζ hζ k t K A E C₀ F G N
  have hC₀ : 0 ≤ C₀ := by
    dsimp only [C₀]
    exact mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
      (pow_nonneg (div_nonneg S.line_pos.le S.scale_pos.le) _)
  let B := C₀ * shortMemoryVertexDecay loss (n + 1) gap
  have hB : 0 ≤ B := mul_nonneg hC₀ (Real.rpow_nonneg (by norm_num) _)
  have hA i word : 0 ≤ A i word := by
    dsimp only [A]
    exact mul_nonneg (by split_ifs <;> positivity)
      (by
        split_ifs
        · unfold KernelChart.sineComponentLabelBudget
          split
          · exact wickChildLabelBudget_nonneg _ _ _ _
          · unfold wickSineSlopeLabelSlice
            split_ifs <;> positivity
        · exact le_rfl)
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
  constructor
  · apply hsumHist (fun h => ∑ α, G h α) _ (mul_nonneg hC₀ hprod)
    intro h
    calc
      _ ≤ ∑ α : Fin (q + q + (n + 1)) → JetLeg,
          ENNReal.ofReal (C₀ * ∏ i, A i (fun l => α ((d.words i).get l))) := by
        apply Finset.sum_le_sum
        intro α _
        refine (hbound D H R gap hvalid S hS hr hs hb hR hline d hdeg h root pivot hpin
          mask a u α loss ζ hζ).1.trans_eq ?_
        congr 1
        dsimp only [A, C₀]
        rw [Finset.prod_mul_distrib]
        ring
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ =>
          mul_nonneg hC₀ (Finset.prod_nonneg (fun i _ => hA i _)))]
        rw [← Finset.mul_sum, wickCompleteLabels_sum_product]
  · apply hsumHist (fun h => ∑ α, F h α) _
      (mul_nonneg (mul_nonneg (by positivity) hB) hprod)
    intro h
    apply wickSineFixedTrim_sum_completeLabels_le_of_rows d (F h) A C B hC.le hB hA
    intro α
    refine (hbound D H R gap hvalid S hS hr hs hb hR hline d hdeg h root pivot hpin
      mask a u α loss ζ hζ).2.trans_eq ?_
    congr 1
    dsimp only [A, B, C₀]
    rw [Finset.prod_mul_distrib]
    ring

end TiltedIsing.Impl.RG.Packet3
