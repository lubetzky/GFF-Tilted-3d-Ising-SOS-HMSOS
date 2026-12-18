-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPretrim

import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineDegreeReserve
import Mathlib.Tactic

/-! # Marked canonical contraction at ordinary child kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem plainChildColorSum {r : ℕ} (d : JetKernelOneStepColorDatum r) (i : Fin r)
    (F : {n : ℕ} → (Fin n → JetLeg) → ℝ) :
    (∑ a : Fin (d.family.words i).length → JetLeg, if d.mask i a then F a else 0) =
      ∑ a : Fin (d.degree i + 2) → JetLeg,
        if jetKernelOneStepWordColorMask (d.color i) a then F a else 0 := by
  let e := Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl JetLeg)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  change (if d.mask i (fun j => a (Fin.cast (d.length i) j)) then
    F (fun j => a (Fin.cast (d.length i) j)) else 0) = _
  have hcast {v w : ℕ} (h : v = w) (α : Fin w → JetLeg) :
      F (fun j : Fin v => α (Fin.cast h j)) = F α := by subst w; rfl
  rw [d.mask_original, hcast]

private theorem markedPlain_label_pretrim_le [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    {r q m : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m)) (hm : 2 ≤ m)
    (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (⟨0, by omega⟩ : Fin m))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (ζ : ℂ)
    (hK : ∀ i, wickJoinedNormAt (K i) κ b (infraredScale D k) < ⊤)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (α : Fin (q + q + m) → JetLeg) :
    let s := infraredScale D k
    let W := b ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (m / 2)‖ *
      ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / (m.factorial : ℝ))
    let B := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r)
    let l i := fun j => α ((d.words i).get j)
    (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ q) *
      (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K ⟨h, α, o⟩)
        κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal ((W * B) * ∏ i, if mask i (l i) then wickChildLabelBudget (K i) κ s (l i) else 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  intro s W B l
  let E := ENNReal.ofReal ((4 / 5 : ℝ) ^ q)
  let J := α ∘ Fin.natAdd (q + q)
  let C o := wickSineCompleteRetainedMass κ s (wickSineMarkedCompleteCoefficient d h g dg s o mask K α)
  have hW : 0 ≤ W := by dsimp only [W]; positivity [S.scale_pos]
  have hHalf : (1 / 2 : ℝ) ^ jetWordOrder J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hC := wickMarkedCompleteCoefficient_incomingMass_le_of_plainChildren D k hκ hb S T
    hS hT hR hη d h root pivot hpin mask K α hdeg hK
  have hBound (o) : (wickJoinedReweight
      (wickMarkedRoot g dg s ζ d mask K ⟨h, α, o⟩) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal W * C o := by
    refine (wickMarkedRoot_joinedPretrim_le (by omega) d g dg κ b s hb.le S.scale_pos ζ
      mask K ⟨h, α, o⟩).trans ?_
    simpa only [W, J, C, Nat.cast_add, Nat.cast_one] using
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hW hHalf)) (C o))
  refine (Finset.sum_le_sum (fun o _ => mul_le_mul_right (hBound o) E)).trans ?_
  simp_rw [mul_left_comm E]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right hC _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hW, ← mul_assoc]

/-- At any actual canonical datum with ordinary child kernels, the
original marked row sum has the usual canonical weight with the
relative activity and the enlarged Gram reserve. This row bound
applies at shell zero and to a plain Taylor contraction. -/
theorem wickMarkedPlain_canonicalPretrim_le_of_shell [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (K : Fin (r + 1) → JetKernel p)
    (ζ : ℂ) (hζ : ζ ≠ 0) (hK : ∀ i, wickJoinedNormAt (K i) κ b (infraredScale D k) < ⊤) :
    let s := infraredScale D k
    (∑ i : WickMarkedRootIndex d.family,
      (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K i) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (250 * η * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖))
        (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          sineBranchDegreeWeight b s (d.degree i + 2) * wickChildLabelBudget (K i) κ s l else 0)) := by
  intro s
  let W := b ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (d.external / 2)‖ *
    ‖((r + 1).factorial : ℂ)⁻¹‖ *
    (‖jetKernelOneStepDatumNormalization d.family‖ / (d.external.factorial : ℝ))
  let N := (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => d.degree i + 2 - d.retained i)) : ℝ)
  let L (i : Fin (r + 1)) := ∑ l : Fin (d.degree i + 2) → JetLeg,
    if jetKernelOneStepWordColorMask (d.color i) l then wickChildLabelBudget (K i) κ s l else 0
  let V := (cΓ * s) ^ (d.pairs - r) * (2 * c₁ / s) ^ r
  let B := 250 * η * V
  let E := (4 / 5 : ℝ) ^ d.pairs
  have hE : 0 < E := by dsimp only [E]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity [S.scale_pos]
  have hB : 0 ≤ B := by dsimp only [B, V]; positivity [S.line_pos, S.gram_pos, S.scale_pos]
  by_cases h : Nonempty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
  · obtain ⟨hist⟩ := h
    have hlen := wickSpanningTrees_card hist.1.property
    have hpair := contractionHistory_le hist.2.val
    simp only [Fintype.card_fin, Finset.length_toList] at hlen hpair
    change hist.1.val.card ≤ d.pairs at hpair
    have hpair' : r + 1 - 1 ≤ d.pairs := by omega
    have hm : 2 ≤ d.external := d.nonconstant
    obtain ⟨root, pivot, hpin⟩ := d.retained_pivot_exists ⟨0, by omega⟩
    have hdeg i : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
    let F (i : Fin (r + 1)) (l : Fin (d.family.words i).length → JetLeg) :=
      if d.mask i l then wickChildLabelBudget (K i) κ s l else 0
    have hF i l : 0 ≤ F i l := by
      dsimp only [F]
      split_ifs
      · exact wickChildLabelBudget_nonneg (K i) κ s l
      · exact le_rfl
    have hL i : (∑ l, F i l) = L i := plainChildColorSum d i (wickChildLabelBudget (K i) κ s)
    let M (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
        (α : Fin (d.pairs + d.pairs + d.external) → JetLeg) :=
      ∑ o, ENNReal.ofReal E *
        (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K ⟨h, α, o⟩)
          κ s).pretrimNorm κ b s
    have hlabel (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
        (∑ α, M h α) ≤ ENNReal.ofReal ((W * B) * ∏ i, L i) := by
      let P (α : Fin (d.pairs + d.pairs + d.external) → JetLeg) :=
        ∏ i, F i (fun j => α ((d.family.words i).get j))
      have hP α : 0 ≤ P α := Finset.prod_nonneg (fun _ _ => hF _ _)
      calc
        _ ≤ ∑ α, ENNReal.ofReal ((W * B) * P α) := by
          apply Finset.sum_le_sum
          intro α _
          exact markedPlain_label_pretrim_le D k hκ hb S T hS hT hR hη
            (q := d.pairs) (m := d.external) d.family hm hdeg root pivot
            hpin d.mask K ζ hK h α
        _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => mul_nonneg (mul_nonneg hW hB) (hP α)),
            ← Finset.mul_sum]
          unfold P
          have he := wickCompleteLabels_sum_product (r := r) (q := d.pairs)
            (n := d.external) d.family F
          congr 2
          refine Eq.trans ?_ (he.trans ?_)
          · apply Finset.sum_congr (by ext; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
            intro α _
            rfl
          · apply Finset.prod_congr (by ext; exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
            intro i _
            exact hL i
    have hC : 0 ≤ (W * B) * ∏ i, L i := by
      simp_rw [← hL]
      exact mul_nonneg (mul_nonneg hW hB) (Finset.prod_nonneg (fun i _ =>
        Finset.sum_nonneg (fun l _ => hF i l)))
    let N' := (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ)
    have hN : N' = N := congrArg (fun v : Fin (r + 1) → ℕ =>
      (Nat.card (JetKernelOneStepAssignedWickTrees v) : ℝ)) (funext d.capacity)
    have hcount : (Nat.card
        (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) ≤ N := by
      rw [← hN]
      dsimp only [N']
      exact_mod_cast jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
    have hall : (∑ h, ∑ α, M h α) ≤ ENNReal.ofReal (N * ((W * B) * ∏ i, L i)) := by
      calc
        _ ≤ ∑ _h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
            ENNReal.ofReal ((W * B) * ∏ i, L i) := Finset.sum_le_sum (fun h _ => hlabel h)
        _ = ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories
            d.family.blackVertex d.family.whiteVertex) : ℝ) * ((W * B) * ∏ i, L i)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC)]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcount hC)
    have hres : ENNReal.ofReal E * (∑ i : WickMarkedRootIndex d.family,
        (wickJoinedReweight (wickMarkedRoot g dg s ζ d.family d.mask K i) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (N * ((W * B) * ∏ i, L i)) := by
      rw [Finset.mul_sum, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
      exact hall
    have hEinv : (ENNReal.ofReal E)⁻¹ = ENNReal.ofReal ((5 / 4 : ℝ) ^ d.pairs) := by
      rw [← ENNReal.ofReal_inv_of_pos hE]
      dsimp only [E]
      rw [← inv_pow]
      norm_num
    have hh := mul_le_mul_right hres (ENNReal.ofReal E)⁻¹
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hE)
      ENNReal.ofReal_ne_top, one_mul, hEinv, ← ENNReal.ofReal_mul (by positivity)] at hh
    refine hh.trans_eq ?_
    congr 1
    have hengineering := sineBranch_markedWeight_eq_engineering_of_history d hpair'
      b s c₁ cΓ η ζ hb S.scale_pos S.gram_pos hζ
    have hengineering' :
        W * (250 * η * ((5 / 4 : ℝ) ^ d.pairs * V)) * N =
          (250 * η) * (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖))
            (Real.sqrt ((5 / 4) * cΓ) / b) (2 * (c₁ / cΓ)) *
            ∏ i, sineBranchDegreeWeight b s (d.degree i + 2)) := by
      simpa only [W, V, N, Nat.add_sub_cancel] using hengineering
    have hp (i : Fin (r + 1)) :
        (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          sineBranchDegreeWeight b s (d.degree i + 2) * wickChildLabelBudget (K i) κ s l else 0) =
          sineBranchDegreeWeight b s (d.degree i + 2) * L i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      split_ifs <;> simp [L]
    calc
      _ = (W * (250 * η * ((5 / 4 : ℝ) ^ d.pairs * V)) * N) * ∏ i, L i := by
        dsimp only [B]
        ring
      _ = _ := by rw [hengineering']; simp_rw [hp, Finset.prod_mul_distrib]; ring
  · letI emptyHistory : IsEmpty (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :=
      not_nonempty_iff.mp h
    simp [WickMarkedRootIndex]

end TiltedIsing.Impl.RG.Packet3
