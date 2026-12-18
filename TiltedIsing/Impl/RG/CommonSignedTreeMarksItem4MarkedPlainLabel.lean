-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainChildMass

/-! # A plain covariance occurrence at a fixed complete label -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The number of line and cofactor occurrences in one history is
polynomial in the pair count. The cofactor entry keeps both indices. -/
theorem item4_wickPrimitiveMark_card_le {q l : ℕ} (hl : l ≤ q) :
    Fintype.card (WickPrimitiveMark l (q - l)) ≤ (q + 1) ^ 2 := by
  simp only [WickPrimitiveMark, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h := Nat.mul_le_mul (Nat.sub_le q l) (Nat.sub_le q l)
  nlinarith only [hl, h]

/-- A single actual covariance mark keeps the complete label, tree
history and original signed contraction. This bound substitutes a
common label profile before summing any of those addresses. -/
theorem item4_wickMarkedPlainLabel_pretrim_le_of_profile [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (hn : 1 ≤ n) (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (ζ : ℂ)
    (hK : ∀ i, wickJoinedNormAt (K i) κ b (infraredScale D k) < ⊤)
    (j : WickMarkedRootIndex d) (A : Fin (r + 1) → ℝ)
    (hL : ∀ i, let l := fun v => j.2.1 ((d.words i).get v)
      (if mask i l then wickChildLabelBudget (K i) κ (infraredScale D k) l else 0) ≤ A i) :
    let s := infraredScale D k
    let W := b ^ (n + 1) * (s / 2) ^ ((n + 1 : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ ((n + 1) / 2)‖ *
      ‖((r + 1).factorial : ℂ)⁻¹‖ * (‖jetKernelOneStepDatumNormalization d‖ / ((n + 1).factorial : ℝ))
    let B := (5 / 4 : ℝ) ^ q * (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r))
    (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K j) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal ((W * B) * ∏ i, A i) := by
  intro s W B
  obtain ⟨h, α, o⟩ := j
  let E := ENNReal.ofReal ((4 / 5 : ℝ) ^ q)
  let P m := wickSineCompleteRetainedMass κ s
    (wickSineMarkedCompleteCoefficient d h g dg s m mask K α)
  let L i := if mask i (fun v => α ((d.words i).get v)) then
      wickChildLabelBudget (K i) κ s (fun v => α ((d.words i).get v)) else 0
  have hW : 0 ≤ W := by dsimp only [W]; positivity [S.scale_pos]
  have hE : 0 < (4 / 5 : ℝ) ^ q := by positivity
  have hEn : E ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hE
  have hEtop : E ≠ ⊤ := ENNReal.ofReal_ne_top
  have hInv : E⁻¹ = ENNReal.ofReal ((5 / 4 : ℝ) ^ q) := by
    dsimp only [E]
    rw [← ENNReal.ofReal_inv_of_pos hE, ← inv_pow]
    norm_num
  have hL₀ i : 0 ≤ L i := by
    dsimp only [L]
    split_ifs
    · exact wickChildLabelBudget_nonneg _ _ _ _
    · exact le_rfl
  have hP : E * P o ≤ ENNReal.ofReal (250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
      ∏ i, A i) := by
    refine (Finset.single_le_sum (s := Finset.univ) (f := fun m => E * P m)
      (fun _ _ => bot_le) (Finset.mem_univ o)).trans ?_
    refine (wickMarkedCompleteCoefficient_incomingMass_le_of_plainChildren D k hκ hb S T
      hS hT hR hη d h root pivot hpin mask K α hdeg hK).trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ => hL₀ i) (fun i _ => hL i))
      (by positivity [S.gram_pos, S.scale_pos, S.line_pos])
  have hP' := mul_le_mul_right hP E⁻¹
  rw [← mul_assoc E⁻¹, ENNReal.inv_mul_cancel hEn hEtop, one_mul, hInv,
    ← ENNReal.ofReal_mul (by positivity)] at hP'
  have hPb : P o ≤ ENNReal.ofReal (B * ∏ i, A i) := by
    simpa only [B, mul_assoc] using hP'
  have hHalf : (1 / 2 : ℝ) ^ jetWordOrder (α ∘ Fin.natAdd (q + q)) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  refine (wickMarkedRoot_joinedPretrim_le hn d g dg κ b s hb.le S.scale_pos ζ
    mask K ⟨h, α, o⟩).trans ?_
  have h₁ : ENNReal.ofReal (W * (1 / 2 : ℝ) ^ jetWordOrder (α ∘ Fin.natAdd (q + q))) ≤
      ENNReal.ofReal W := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hW hHalf)
  refine (mul_le_mul' h₁ hPb).trans_eq ?_
  rw [← ENNReal.ofReal_mul hW]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
