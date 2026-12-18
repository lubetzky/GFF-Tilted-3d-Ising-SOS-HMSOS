-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBirthEnvelope

import Mathlib.Tactic

/-! # The complete marked remainder birth on a positive shell -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

private theorem carryBirth_localCap_le (m : ℕ) (keep : List (Option ℕ) → Prop) (tag : Bool)
    (hkeep : tag = true → ¬ keep [])
    {b q G a : ℝ} :
    (if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * (a * G))) else 0) ≤
      ENNReal.ofReal (((Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2))) *
        ((if tag then q else 1) * G ^ (m + 1)) * a) := by
  cases m with
  | succ m => simp only [Nat.succ_ne_zero, false_and, ite_false, zero_le]
  | zero =>
    cases tag with
    | true =>
      rw [ite_eq_right (fun h => hkeep rfl h.2)]
      exact zero_le
    | false =>
      by_cases hk : keep []
      · simp only [hk, and_true, ite_true, Bool.false_eq_true, ite_false, Nat.zero_add, pow_one, one_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
      · rw [ite_eq_right (fun h => hk h.2)]
        exact zero_le

/-- The carry and both Wick arities produce one marked birth envelope at
the actual outgoing remainder, with a common constant in the two tag
classes. The positive predecessor envelopes are the inputs of this
internal induction step. -/
theorem addressRemainderChange_positiveBirth_env_of_admissible
    {D : KernelChart} {b c₁ cΓ M Cs B₀ : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cz δ q η aIn : ℝ}
      {a : ℕ → ℝ},
      j + 1 ≤ J → D.sampler.Valid D.shell (j + 2) → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let t := j + 1
      let s := infraredScale D.shell t
      let G := (2 : ℝ) ^ (η * (t : ℝ))
      let X := P.toPrimitive.replaceBefore Q.toPrimitive t
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive (t + 1)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let T := D.item5PositiveAddressTransport
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag,
        Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z t F τ (keep tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ Z : Item5PrimitivePrefix D, Z = X ∨ Z = Y → ∀ tag o, o ≤ m →
        Env (item5RelativeOccurrenceRow (Z.addressRemainder t) (T.remainder Z t o) F (w tag) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (t + 1))
        (T.marked X Y (t + 1) m) F (w tag) κ b (infraredScale D.shell (t + 1))
        (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  obtain ⟨κ₀, hκ₀, hBirth⟩ := addressRemainderChange_birth_env_of_admissible_and_wick D
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨K, hK, hK₁, hBirth⟩ := hBirth κ hκ hκle
  intro U m B hB
  obtain ⟨Cw, hCw, hWick⟩ :=
    sourceWick_positiveBirth_env_of_admissible (D := D) hb hc₁ hcΓ hM hCs hB₀ hdegree m B hB
  let L := (Fintype.card (Fin 2 → JetLeg) : ℝ) * (3 * (b ^ 2 / 2))
  have hL : 0 ≤ L := by unfold L; positivity
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hK₁)) hK
  refine ⟨K.toReal * (3 * B + L + (Cw + Cw)), mul_pos hKpos (by positivity), ?_⟩
  intro P Q j J F tags κWide τ bWide ρ Cend Cz δ q η aIn a hj hv hτ hrate hδ hq hz hzδ
    hUδ hLam hP hQ hDiff hTagsP hTagsQ t s G X Y keep w T hOrd hPred tag
  have hW := hWick P Q j J F tags hj hκ.le hτ hrate hδ hq hz hzδ hUδ hLam hP hQ
    hDiff hTagsP hTagsQ hOrd hPred
  have h := hBirth P Q t J hj hv F m b τ (keep tag) (zero_lt_one.trans_le hb) hz hP hQ hDiff
    _ _ _ (hPred X (Or.inl rfl) tag m le_rfl) (hW true tag) (hW false tag)
  refine h.of_le (fun _ _ => le_rfl) ?_
  let act := (if tag then q else 1 : ℝ) * G ^ (m + 1)
  have ha := (hDiff.2.2.2 t hj).1
  have hG : 0 ≤ G := by unfold G; positivity
  have hact : 0 ≤ act := mul_nonneg (by cases tag <;> simp [hq]) (pow_nonneg hG _)
  have hloc := carryBirth_localCap_le m (keep tag) tag (b := b) (q := q) (G := G) (a := a t)
    (fun htag hk => by simp [keep, htag] at hk)
  have hRatio :
      ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) =
        ENNReal.ofReal ((3 * B) * act * a t) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  have hWickSum :
      ENNReal.ofReal (Cw * (if tag then q else 1) * G ^ (m + 1) * a t) +
        ENNReal.ofReal (Cw * (if tag then q else 1) * G ^ (m + 1) * a t) =
      ENNReal.ofReal ((Cw + Cw) * act * a t) := by
    have he : Cw * (if tag then q else 1) * G ^ (m + 1) = Cw * act :=
      mul_assoc _ _ _
    rw [he, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  change K * ((ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) + _) + _) ≤ _
  rw [hRatio, hWickSum]
  refine (mul_le_mul_right (add_le_add (add_le_add le_rfl hloc) le_rfl) K).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  nth_rw 1 [← ENNReal.ofReal_toReal hK]
  rw [← ENNReal.ofReal_mul hKpos.le]
  apply le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold act
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
