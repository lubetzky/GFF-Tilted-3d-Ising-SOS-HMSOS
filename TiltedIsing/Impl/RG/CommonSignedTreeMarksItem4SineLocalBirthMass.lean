-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineLocalMass

import Mathlib.Tactic

/-! # The combined sine directions at a prescribed local birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private def item4SineLocalComponent : Bool → Type
  | false => Fin 2 ⊕ (Fin 2 × Fin 2)
  | true => Unit

@[instance_reducible] private def item4SineLocalComponentFintype (i : Bool) : Fintype (item4SineLocalComponent i) :=
  match i with
  | false => inferInstanceAs (Fintype (Fin 2 ⊕ (Fin 2 × Fin 2)))
  | true => inferInstanceAs (Fintype Unit)

attribute [local instance] item4SineLocalComponentFintype

private def item4SineLocalMark (i : Bool) : item4SineLocalComponent i → SineLocalMark :=
  match i with
  | false => Sum.elim .mass (fun wa => .slope wa.1 wa.2)
  | true => fun _ => .quartic

private noncomputable def item4SineLocalCoefficient (ζ q : ℂ) (v : JetFlowLocalVector × ℂ)
    (i : Bool) : item4SineLocalComponent i → ℂ :=
  match i with
  | false => Sum.elim v.1.1 (fun wa => v.1.2.1 wa.1 wa.2)
  | true => fun _ => v.1.2.2 + 2 * ζ⁻¹ * q * v.2

private theorem item4_sineLocalComponent_sum (D : KernelChart) (hD : D.loc = .sine)
    {j : ℕ} (H : Hist (j + 1)) (q : ℂ) (v : JetFlowLocalVector × ℂ) (i : Bool)
    (hζ : 1 + KernelChart.z H ≠ 0) :
    let ζ := 1 + KernelChart.z H
    (JetKernel.tsum fun w : item4SineLocalComponent i =>
      D.sineLocalMarkKernel H (item4SineLocalMark i w) (item4SineLocalCoefficient ζ q v i w)) =
        if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
        else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩ := by
  let ζ := 1 + KernelChart.z H
  have hQuartic : ζ ^ 2 * (v.1.2.2 + 2 * ζ⁻¹ * q * v.2) =
      ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2 := by
    have h : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ
    linear_combination (2 * ζ * q * v.2) * h
  apply JetKernel.ext_value
  funext n a x
  cases i
  · change (∑' w : Fin 2 ⊕ (Fin 2 × Fin 2), (D.sineLocalMarkKernel H
        (Sum.elim .mass (fun wa => .slope wa.1 wa.2) w)
        (Sum.elim v.1.1 (fun wa => v.1.2.1 wa.1 wa.2) w)).value n a x) =
      (D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩).value n a x
    rw [tsum_fintype, Fintype.sum_sum_type]
    simp only [KernelChart.embed, hD, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      Sum.elim_inl, Sum.elim_inr, KernelChart.sineLocalMarkKernel, mul_zero]
    have hQ : (jetLocalQuartic D.p 0).value n a x = 0 := by simp [jetLocalQuartic, JetKernel.onsite]
    have hS (wa : Fin 2 × Fin 2) :
        (jetLocalQuadratic D.p wa.1 (JetMultiIndex.unit wa.2) 0).value n a x = 0 := by
      simp [jetLocalQuadratic, JetKernel.onsite]
    simp only [hQ, hS, Finset.sum_const_zero, add_zero]
  · change (∑' _ : Unit, (D.sineLocalMarkKernel H .quartic
      (v.1.2.2 + 2 * ζ⁻¹ * q * v.2)).value n a x) =
        (jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)).value n a x
    rw [tsum_fintype, Fintype.sum_unique]
    change (jetLocalQuartic D.p (ζ ^ 2 * (v.1.2.2 + 2 * ζ⁻¹ * q * v.2))).value n a x = _
    rw [hQuartic]

private theorem item4_sineLocalComponent_budget (D : KernelChart) {j : ℕ} (H : Hist (j + 1))
    (b M ε : ℝ) (hb : 1 ≤ b) (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (q : ℂ) (hq : ‖q‖ ≤ ε) (v : JetFlowLocalVector × ℂ)
    (hζ : 1 + KernelChart.z H ≠ 0) (hζ₂ : ‖1 + KernelChart.z H‖ ≤ 2) :
    let ζ := 1 + KernelChart.z H
    (∑' i : Bool, ∑ w : item4SineLocalComponent i,
      ENNReal.ofReal (D.sineLocalMarkActivity H (item4SineLocalMark i w)
        (item4SineLocalCoefficient ζ q v i w) b M)) ≤
    ENNReal.ofReal (((2 + 4 * M) * b ^ 2 + 4 * b ^ 4) * (‖v.1‖ + ε * ‖v.2‖)) := by
  intro ζ
  have hDir : 0 ≤ ‖v.1‖ + ε * ‖v.2‖ := by positivity
  let A := ‖v.1‖ + ε * ‖v.2‖
  let L := (2 + 4 * M) * b ^ 2 + 4 * b ^ 4
  have hA : 0 ≤ A := hDir
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let F (i : Bool) (w : item4SineLocalComponent i) :=
    ENNReal.ofReal (D.sineLocalMarkActivity H (item4SineLocalMark i w)
      (item4SineLocalCoefficient ζ q v i w) b M)
  have hMassCoord (w : Fin 2) : F false (.inl w) ≤ ENNReal.ofReal (b ^ 2 * A) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ w).trans
      ((norm_fst_le _).trans (le_add_of_nonneg_right (mul_nonneg hε (norm_nonneg _))))) (sq_nonneg _))
  have hSlopeCoord (w : Fin 2 × Fin 2) : F false (.inr w) ≤ ENNReal.ofReal (M * b ^ 2 * A) := by
    apply ENNReal.ofReal_le_ofReal
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_le_pi_norm _ w.2).trans ((norm_le_pi_norm _ w.1).trans
      ((norm_fst_le _).trans ((norm_snd_le _).trans
        (le_add_of_nonneg_right (mul_nonneg hε (norm_nonneg _))))))
  have hQ : ‖v.1.2.2‖ ≤ ‖v.1‖ := (norm_snd_le _).trans (norm_snd_le _)
  have hQuarticValue : ζ ^ 2 * (v.1.2.2 + 2 * ζ⁻¹ * q * v.2) =
        ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2 := by
    linear_combination (2 * ζ * q * v.2) * (mul_inv_cancel₀ hζ)
  have hQuartic : F true () ≤ ENNReal.ofReal (4 * b ^ 4 * A) := by
    apply ENNReal.ofReal_le_ofReal
    change b ^ 4 * ‖ζ ^ 2 * (v.1.2.2 + 2 * ζ⁻¹ * q * v.2)‖ ≤ _
    rw [hQuarticValue]
    have hV : ‖ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2‖ ≤ 4 * A := by
      apply (norm_add_le _ _).trans
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      have hFirst := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ₂ 2) hQ
        (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ) ^ 2)
      have hSecond := mul_le_mul (mul_le_mul_of_nonneg_left hζ₂ (by norm_num : 0 ≤ (2 : ℝ))) hq
        (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ) * 2)
      have hSecond := mul_le_mul_of_nonneg_right hSecond (norm_nonneg v.2)
      dsimp only [A]
      nlinarith only [hFirst, hSecond]
    exact (mul_le_mul_of_nonneg_left hV (pow_nonneg (zero_le_one.trans hb) _)).trans_eq (by ring)
  change (∑' i, ∑ w, F i w) ≤ ENNReal.ofReal (L * A)
  rw [tsum_fintype, Fintype.sum_bool, add_comm]
  change (∑ w : Fin 2 ⊕ (Fin 2 × Fin 2), F false w) + (∑ w : Unit, F true w) ≤ _
  have hTrue : (∑ w : Unit, F true w) = F true () := Fintype.sum_unique _
  rw [hTrue, Fintype.sum_sum_type]
  refine (add_le_add (add_le_add
    (Finset.sum_le_sum (fun w _ => hMassCoord w))
    (Finset.sum_le_sum (fun w _ => hSlopeCoord w))) hQuartic).trans ?_
  have h₂ : ENNReal.ofReal (2 * (b ^ 2 * A)) = 2 * ENNReal.ofReal (b ^ 2 * A) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h₄ : ENNReal.ofReal (4 * (M * b ^ 2 * A)) = 4 * ENNReal.ofReal (M * b ^ 2 * A) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, Nat.reduceMul,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [← h₂, ← h₄, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (congrArg ENNReal.ofReal (by dsimp only [L]; ring)).le

/-- The two actual prescribed local replacements on the sine chart
have a uniform branching birth mass. Their quadratic direction
resolves into the two mass and four signed slope components in the
selected child, with the original ordered sibling addresses retained. -/
theorem KernelChart.item4_sineLocalBirth_branchPretrim_of_split (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ M b : ℝ},
        let s := infraredScale D.shell (j + 1)
        let ζ := 1 + KernelChart.z H
        ∀ (S : SineBranchShellControl g κ s c₁ cΓ M), 1 ≤ b → 1 ≤ M →
        ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
        ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
        (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ w : sineAddressComponents a,
          D.sineInputActivity H R a w κ b s S.radius) ≤ ENNReal.ofReal x →
        ∀ (ε : ℝ) (q : ℂ) (v : JetFlowLocalVector × ℂ), 0 ≤ ε → ‖q‖ ≤ ε →
        let K (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
          else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩
        let U := D.taylorMarkInput H R
        let B (a : SingleMarkBranchIx U.Ix Bool) :=
          let children := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p) (K a.2.2.2.1)
            (fun i => U.term (a.2.2.2.2 i))
          ((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 children).smul
            ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ
        (∑' a, (wickJoinedReweight (B a) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
          (2 * (c₁ / cΓ) * x * ((2 + 4 * M) * b ^ 2 + 4 * b ^ 4) * (‖v.1‖ + ε * ‖v.2‖)) := by
  obtain ⟨cap, hcap, hMass⟩ := D.item4_sineLocalResolvedBranch_pretrim_of_splitBudget hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  intro j H R g hv c₁ cΓ M b s ζ S hb hM hz hreserve hR x hx hsmall hS ε q v hε hq K U B
  have hp : 0 < ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hp
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have h := norm_add_le (ζ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  let A := ‖v.1‖ + ε * ‖v.2‖
  let L := (2 + 4 * M) * b ^ 2 + 4 * b ^ 4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hBudget := item4_sineLocalComponent_budget D H b M ε hb hM hε q hq v hζ hζ₂
  have h := hMass κ hκ hκcap H R g item4SineLocalComponent item4SineLocalMark
    (item4SineLocalCoefficient ζ q v) hv S hb (zero_le_one.trans hM) hζ hreserve hR x hx hsmall hS
      (L * A) (mul_nonneg hL hA) hBudget
  let P (F : Bool → JetKernel D.p) (a : SingleMarkBranchIx U.Ix Bool) :=
    let children := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p) (F a.2.2.2.1)
      (fun i => U.term (a.2.2.2.2 i))
    ((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 children).smul
      ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ
  let F (i : Bool) := JetKernel.tsum (fun w : item4SineLocalComponent i =>
    D.sineLocalMarkKernel H (item4SineLocalMark i w) (item4SineLocalCoefficient ζ q v i w))
  have hFK : F = K := funext fun i => item4_sineLocalComponent_sum D hD H q v i hζ
  change (∑' a, (wickJoinedReweight (P F a) κ s).pretrimNorm κ b s) ≤ _ at h
  rw [hFK] at h
  have h' : (∑' a, (wickJoinedReweight (B a) κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x * (L * A)) := h
  exact h'.trans_eq (congrArg ENNReal.ofReal (by dsimp only [L, A]; ring))

end TiltedIsing.Impl.RG.Packet3
