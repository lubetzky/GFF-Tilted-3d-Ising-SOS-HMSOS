-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileBranchBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileUnaryBirth

import Mathlib.Tactic

/-! # Uniform positive-shell birth bound for both field-bearing Wick sectors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- At each positive chronological birth, the same constant controls unary
and branching occurrences at the original cutoff, in both tag classes. -/
theorem unitSourceWick_positiveBirth_env_of_admissible
    {D : KernelChart} {b c₁ cΓ M B₀ : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
      {a : ℕ → ℝ},
      j + 1 ≤ J → 0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let s := infraredScale D.shell t
      let G := item5UnitProfile k t
      let P₀ := P.toPrimitive.withUnitSource k e v w₀
      let Q₀ := Q.toPrimitive.withUnitSource k e v w₀
      let X := P₀.replaceBefore Q₀ t
      let Y := P₀.replaceBefore Q₀ (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let T := D.item5PositiveAddressTransport
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag o, o ≤ m →
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t o) F (w tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      ∀ unary tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y t unary)
        (T.wick X Y t unary m) F (w tag) κ b s (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  intro U
  obtain ⟨Cb, hCb, hBranch⟩ :=
    unitSourceWickBranch_birth_env_of_admissible hb hc₁ hcΓ hM hB₀ hdegree m B hB
  let R := (2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)
  let S := 32 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let Cu := (18 * R + (193 / 96) * S) * B
  have hSelf : 0 ≤ jetKernelOneStepSelfConstant :=
    zero_le_one.trans (by simpa using jetKernelOneStep_le_self_constant 0)
  have hR : 0 ≤ R := by unfold R; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hCu : 0 ≤ Cu := by unfold Cu; positivity
  refine ⟨Cb + Cu, add_pos_of_pos_of_nonneg hCb hCu, ?_⟩
  intro P Q k e v w₀ j J F tags κ κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hPQ hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred unary tag
  have ha : 0 ≤ a t := (hPQ.2.2.2 t hj).1
  have hact : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hscale (x y : ℝ) (hxy : x ≤ y) :
      ENNReal.ofReal (x * (if tag then q else 1) * G ^ (m + 1) * a t) ≤
        ENNReal.ofReal (y * (if tag then q else 1) * G ^ (m + 1) * a t) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hact) (pow_nonneg hG _)) ha)
  cases unary with
  | false =>
    exact (hBranch P Q k e v w₀ j J F tags hj hκ hτ hrate hδ hq hsmall hzδ hUδ hLam hP hQ hPQ
      hTagsP hTagsQ hOrd hPred tag).of_le (fun _ _ => le_rfl) (hscale _ _ (le_add_of_nonneg_right hCu))
  | true =>
    have hroot : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := Real.le_sqrt_of_sq_le
      (by simpa only [one_pow] using (Real.le_sqrt_of_sq_le (by norm_num) : (1 : ℝ) ≤ Real.sqrt 2))
    have hκWide : κ ≤ κWide := (le_add_of_nonneg_right hτ).trans
      ((le_mul_of_one_le_right (add_nonneg hκ hτ) hroot).trans hrate)
    let B' (_ : Bool) := ENNReal.ofReal (G ^ (m + 1) * B)
    have hpred (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (z : Bool) :
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t m) F (w z) κ b s s)
          ((if z then ENNReal.ofReal q else 1) * B' z) := by
      refine (hPred Z hZ z m le_rfl).of_le (fun _ _ => le_rfl) (le_of_eq ?_)
      cases z
      · simp [B']
      · rw [ite_eq_left rfl, ite_eq_left rfl, mul_assoc, ENNReal.ofReal_mul hq]
    have h := unitSourceWickUnary_birth_env_of_admissible P Q k e v w₀ t m J hj F τ tags hκ hκWide
      (zero_lt_one.trans_le hb) hcΓ hM hdegree hsmall hP hQ hPQ (ENNReal.ofReal q) B' B'
      (hpred X (Or.inl rfl)) (hpred Y (Or.inr rfl)) tag
    refine h.of_le (fun _ _ => le_rfl) ?_
    apply le_trans (b := ENNReal.ofReal (Cu * (if tag then q else 1) * G ^ (m + 1) * a t))
    swap
    · exact hscale _ _ (le_add_of_nonneg_left hCb.le)
    let act := (if tag then q else 1 : ℝ)
    have he : (if tag then ENNReal.ofReal q else 1) = ENNReal.ofReal act := by
      cases tag <;> simp [act]
    change (if tag then ENNReal.ofReal q else 1) *
      (ENNReal.ofReal (18 * a t) * ENNReal.ofReal R * B' tag +
        ENNReal.ofReal ((193 / 96) * a t) * ENNReal.ofReal S * B' tag) ≤ _
    rw [he, mul_assoc (ENNReal.ofReal (18 * a t)), mul_assoc (ENNReal.ofReal ((193 / 96) * a t))]
    unfold B'
    rw [← ENNReal.ofReal_mul hR, ← ENNReal.ofReal_mul hS,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 18 * a t),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (193 / 96) * a t),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hact]
    apply le_of_eq (congrArg ENNReal.ofReal ?_)
    unfold Cu
    ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
