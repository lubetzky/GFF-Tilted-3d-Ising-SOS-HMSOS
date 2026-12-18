-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchPretrim
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity

import Mathlib.Tactic

/-! # Dimensionless pre-trim bound on canonical branching components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The weighted complete-label slice of an actual old-unit component.
The radius factor comes from the signed displacement sum. -/
@[expose] noncomputable def KernelChart.sineInputChargedSlice (D : KernelChart)
    {j n : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (κ s radius : ℝ) (a : Fin n → JetLeg) : ℝ :=
  (if (D.sineInputSlopeComponent H R i u).isSome then radius else 1) *
    D.sineComponentLabelBudget H R i u κ s a

theorem KernelChart.sineInputChargedSlice_nonneg (D : KernelChart)
    {j n : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (κ s radius : ℝ) (hr : 0 ≤ radius) (a : Fin n → JetLeg) :
    0 ≤ D.sineInputChargedSlice H R i u κ s radius a := by
  unfold KernelChart.sineInputChargedSlice KernelChart.sineComponentLabelBudget
  cases h : D.sineInputSlopeComponent H R i u with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, one_mul]
    exact wickChildLabelBudget_nonneg _ _ _ _
  | some v =>
    rcases v with ⟨wa, c⟩
    simp only [Option.isSome_some, ite_true]
    apply mul_nonneg hr
    unfold wickSineSlopeLabelSlice
    split_ifs <;> positivity

private theorem sineBranch_reindex_child_color {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (i : Fin r) (A : (Fin (d.degree i + 2) → JetLeg) → ℝ) :
    (∑ l : Fin (d.family.words i).length → JetLeg, if d.mask i l then
      A (fun k => l (Fin.cast (d.length i).symm k)) else 0) =
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A l else 0 := by
  let e : (Fin (d.degree i + 2) → JetLeg) ≃ (Fin (d.family.words i).length → JetLeg) :=
    Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  change (if d.mask i (fun k => l (Fin.cast (d.length i) k)) then
    A (fun k => l (Fin.cast (d.length i) (Fin.cast (d.length i).symm k))) else 0) = _
  simp only [Fin.cast_cast, Fin.cast_eq_self, d.mask_original]

/-- One literal branching component is bounded by the canonical
positive assignment weight times its disjoint dimensionless slices. -/
theorem KernelChart.sineComponent_canonicalPretrim_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : KernelChart) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        JetSamplingKernel.Valid D.shell (j + 2) →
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
        ∀ {r : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
            (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 2)) → sineAddressComponents (a i))
            (ζ : ℂ), ζ ≠ 0 →
        let K i := D.sineInputComponent H R (a i) (u i)
        let o := ((JetKernel.oneStepColorContraction (D.oldUnitPair H) (r + 2) d K).smul
          ((r + 2).factorial : ℂ)⁻¹).normalize ζ
        let P (i : Fin (r + 2)) (l : Fin (d.degree i + 2) → JetLeg) :=
          sineBranchDegreeWeight b s (d.degree i + 2) * D.sineInputChargedSlice H R
            (a i) (u i) κ s radius l
        (wickJoinedReweight o κ s).pretrimNorm κ b s ≤ ENNReal.ofReal
          (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
            ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then P i l else 0) := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_pretrimMass_le_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hbound κ hκ hκcap
  intro D j H R hvalid s c₁ cΓ radius b S hS hr hs hb hR hline r d a u ζ hζ K o P
  have hm : 2 ≤ d.external := d.nonconstant
  obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
  have heven i : Even (d.family.words i).length := by rw [d.length]; exact d.even i
  have hdeg i : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  have hc := hbound D H R 0 hvalid S hS hr hs hb hR hline
    (r := r + 1) (q := d.pairs) (m := d.external) d.family hm heven hdeg root pivot hpin d.mask a u ζ
  refine hc.trans ?_
  split_ifs with hn
  · obtain ⟨hist⟩ := hn
    have hlen := wickSpanningTrees_card hist.1.property
    have hpair := contractionHistory_le hist.2.val
    simp only [Fintype.card_fin, Finset.length_toList] at hlen hpair
    have hpair' : r + 2 - 1 ≤ d.pairs := by omega
    have hengineering := sineBranchWeight_eq_engineering_of_history d hpair' b s c₁ cΓ ζ
      hb S.scale_pos S.gram_pos hζ
    dsimp only at hengineering
    apply le_of_eq
    congr 1
    have hsum (i : Fin (r + 2)) :
        (∑ word : Fin (d.family.words i).length → JetLeg,
          (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
            (if d.mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)) =
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0 := by
      rw [← sineBranch_reindex_child_color d i (D.sineInputChargedSlice H R (a i) (u i) κ s radius)]
      apply Finset.sum_congr rfl
      intro word _
      have hcast {f g : ℕ} (e : f = g) (l : Fin f → JetLeg) :
          D.sineInputChargedSlice H R (a i) (u i) κ s radius l =
            D.sineInputChargedSlice H R (a i) (u i) κ s radius
              (fun k : Fin g => l (Fin.cast e.symm k)) := by subst g; simp
      by_cases hl : d.mask i word
      · simpa only [hl, ite_true, KernelChart.sineInputChargedSlice] using hcast (d.length i) word
      · simp only [hl, ite_false, mul_zero]
    -- Pull the common child degree weight through its finite color sum.
    have hP (i : Fin (r + 2)) : (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        P i l else 0) = sineBranchDegreeWeight b s (d.degree i + 2) *
          ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
            D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp [P]
    let L (i : Fin (r + 2)) :=
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        D.sineInputChargedSlice H R (a i) (u i) κ s radius l else 0
    let M (i : Fin (r + 2)) :=
      ∑ word : Fin (d.family.words i).length → JetLeg,
        (if (D.sineInputSlopeComponent H R (a i) (u i)).isSome then radius else 1) *
          (if d.mask i word then D.sineComponentLabelBudget H R (a i) (u i) κ s word else 0)
    let W := b ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 2).factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ))
    let V := (cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1)
    let T := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ)
    let N := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i)) : ℝ)
    let weight := sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ)
    have hTN : T = N := by
      exact congrArg (fun v : Fin (r + 2) → ℕ =>
        (Nat.card (JetKernelOneStepAssignedWickTrees v) : ℝ)) (funext d.capacity)
    have hM : (∏ i, M i) = ∏ i, L i :=
      Finset.prod_congr rfl (fun i _ => hsum i)
    have hWP : W * V * N = weight * ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
      simpa only [show r + 2 - 1 = r + 1 by omega] using hengineering
    calc
      _ = W * (T * (V * ∏ i, M i)) := rfl
      _ = (W * V * N) * ∏ i, L i := by rw [hM, hTN]; ring
      _ = _ := by rw [hWP]; simp only [hP, Finset.prod_mul_distrib, mul_assoc]; rfl
  · exact bot_le

end TiltedIsing.Impl.RG.Packet3
