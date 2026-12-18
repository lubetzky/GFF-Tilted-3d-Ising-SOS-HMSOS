-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineTrimHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineDegreeReserve

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelSum
import Mathlib.Tactic

/-! # Canonical complete-label sums for a fresh sine covariance mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem markedCoefficient_eq_zero_of_input_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (hzero : ∀ x : Fin (q + q + (n + 1)) → Pt,
      jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i)) = 0) :
    wickSineMarkedCompleteCoefficient d h g dg s o mask K α = 0 := by
  funext x
  unfold wickSineMarkedCompleteCoefficient
  calc
    _ = ∑' _ : Fin (q + q) → JetLeg × Pt, (0 : ℂ) := by
      apply tsum_congr
      intro u
      let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
      change (if (fun i => (z i).1) = α then wickSineMarkedCompleteRow d h g dg s o mask K z else 0) = 0
      split_ifs with hz
      · have he : z = fun i => (α i, (z i).2) :=
          funext fun i => Prod.ext (congrFun hz i) rfl
        have hprod := hzero (fun i => (z i).2)
        rw [← he] at hprod
        rw [wickSineMarkedCompleteRow, hprod, zero_mul]
      · rfl
    _ = _ := by simp

/-- At an actual component tuple the child factors are disjoint masked
slices. A vanishing complete label discharges every marked coefficient;
otherwise the actual slope leaves justify the signed displacement sum. -/
theorem KernelChart.sineComponent_markedHistoryMass_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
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
        let B := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          (∏ i, if active i then radius else 1) * ∏ i, N i
        let coef o := wickSineMarkedCompleteCoefficient d h (D.oldUnitPair H) dg s o mask K α
        ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
          wickSineMarkedFixedTrimMass D.shell k κ J (ENNReal.ofReal ((4 / 5 : ℝ) ^ q)) coef ≤
          ENNReal.ofReal ((1 + C * (wickSineTrimBranches J).card) * B *
            shortMemoryVertexDecay loss (n + 1) gap) := by
  obtain ⟨cap, hcap, hbound⟩ := wickHistory_sineMarkedFixedTrimMass_le_of_rows
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R gap hvalid dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hline hdline
    r q n _ d hdeg h root pivot hpin mask a u α loss ζ hζ k t J K active word N E B coef
  let A (x : Fin (q + q + (n + 1)) → Pt) :=
    jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i))
  by_cases hzero : ∀ x, A x = 0
  · have hc o : coef o = 0 :=
      markedCoefficient_eq_zero_of_input_zero d h _ _ s o mask K α hzero
    simp [wickSineMarkedFixedTrimMass, hc, wickSineCompleteRetainedMass, wickSineCompleteSampleMass]
  · have hmask (i : Fin (r + 1)) : mask i (word i) := by
      by_contra hi
      apply hzero
      intro x
      unfold A jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right hi
    obtain ⟨L, hL⟩ := (D.sineLeaves_or_zero_of_componentLabels H R d h mask a u s α).resolve_left hzero
    have hactive i : (L i).elim 1 (fun _ => radius) = if active i then radius else 1 := by
      have he := congrArg Option.isSome (hL i).1
      rw [← show (L i).isSome = active i by simpa only [Option.isSome_map, active] using he]
      cases L i <;> rfl
    have hfin i : (K i).FiniteAt κ b s :=
      D.sineInputComponent_finiteAt_of_joined H R κ b s hκ.le S.scale_pos hR (a i) (u i)
    have hchild i := D.sineComponentLabelBudget_centered_of_joined H R κ b s hb S.scale_pos hR
      d mask i a u (pivot i) (hdeg i) (L i) α (hL i).1
      (fun leaf he => ((hL i).2 leaf he).2.1)
    have hmass := hbound D.shell (j + 1) gap hvalid S T hS hT hr hη hs hb d h root pivot hpin
      mask K L α N hfin hdeg (fun i leaf he => ((hL i).2 leaf he).1)
      (fun i leaf he => ((hL i).2 leaf he).2.1) hline hdline
      (fun i => (hchild i).1) (fun i => by
        unfold N
        rw [ite_eq_left (hmask i)]
        exact (hchild i).2) loss ζ hζ
    simpa only [hactive] using hmass

/-- The disjoint child label sums and the canonical compatible history
count retain every distinguished covariance occurrence. -/
theorem KernelChart.sineComponent_markedCompleteLabelSum_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p) (gap : ℕ),
        JetSamplingKernel.Valid D.shell (j + 1 + (gap + 1)) →
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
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
          if mask i word then D.sineInputChargedSlice H R (a i) (u i) κ s radius word else 0
        let E := (2 : ℝ) ^ ((2 - ((n + 1 : ℕ) : ℝ) / 2) * ((gap : ℝ) + 1)) *
          ‖(∏ i, ζ i) ^ (n + 1)‖
        let B := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          shortMemoryVertexDecay loss (n + 1) gap
        let M (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (α : Fin (q + q + (n + 1)) → JetLeg) :=
          let J := α ∘ Fin.natAdd (q + q)
          ENNReal.ofReal (E * (t / s) ^ jetWordOrder J) *
            wickSineMarkedFixedTrimMass D.shell k κ J (ENNReal.ofReal ((4 / 5 : ℝ) ^ q))
              (fun o => wickSineMarkedCompleteCoefficient d h (D.oldUnitPair H) dg s o mask K α)
        let N := (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim d.blackVertex d.whiteVertex j = v})) : ℝ)
        (∑ h, ∑ α, M h α) ≤ ENNReal.ofReal
          (N * ((1 + C * (4 * Fintype.card JetMultiIndex : ℕ)) * B * ∏ i, ∑ word, A i word)) := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_markedHistoryMass_le_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  refine ⟨C, hC, ?_⟩
  intro D j H R gap hvalid dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hline hdline
    r q n _ d hdeg root pivot hpin mask a u loss ζ hζ k t K A E B M N
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (by positivity [S.gram_pos, S.scale_pos, S.line_pos])
      (Real.rpow_nonneg (by norm_num) _)
  have hA i word : 0 ≤ A i word := by
    unfold A
    split_ifs
    · exact D.sineInputChargedSlice_nonneg H R _ _ κ s radius hr.le word
    · exact le_rfl
  let coeff := (1 + C * (4 * Fintype.card JetMultiIndex : ℕ)) * B * ∏ i, ∑ word, A i word
  have hcoeff : 0 ≤ coeff := by
    dsimp only [coeff]
    positivity [Finset.prod_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun w _ => hA i w))]
  calc
    _ ≤ ∑ _h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex, ENNReal.ofReal coeff := by
      apply Finset.sum_le_sum
      intro h _
      apply wickSineFixedTrim_sum_completeLabels_le_of_rows d (M h) A C B hC.le hB hA
      intro α
      refine (hbound D H R gap hvalid S T hS hT hr hη hs hb hR hline hdline d hdeg h
        root pivot hpin mask a u α loss ζ hζ).trans_eq ?_
      congr 1
      dsimp only [B, A, KernelChart.sineInputChargedSlice]
      have hterm (i : Fin (r + 1)) :
          (if mask i (fun l => α ((d.words i).get l)) then
            (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
              D.sineComponentLabelBudget H R (a i) (u i) κ s (fun l => α ((d.words i).get l))
          else 0) =
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if mask i (fun l => α ((d.words i).get l)) then
              D.sineComponentLabelBudget H R (a i) (u i) κ s (fun l => α ((d.words i).get l))
            else 0) := by
        split_ifs <;> simp
      simp_rw [hterm, Finset.prod_mul_distrib]
      ring
    _ = ENNReal.ofReal ((Nat.card
        (JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) : ℝ) * coeff) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hcoeff)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by
        dsimp only [N]
        exact_mod_cast jetKernelOneStep_wick_histories_card_le d.blackVertex d.whiteVertex) hcoeff)

end TiltedIsing.Impl.RG.Packet3
