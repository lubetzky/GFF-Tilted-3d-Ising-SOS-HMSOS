-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileWickBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FixedSourceBirthTrim

import Mathlib.Tactic

/-! # The outgoing unit birth seed on a positive shell -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- A positive primitive switch acting on the fixed unit is bounded at
the outgoing remainder by the current unit profile and the primitive
activity. The same bound applies at coincidence of the unit and
primitive birth shells. -/
theorem unitSourceRemainder_positiveBirth_env_of_admissible
    (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ {b c₁ cΓ M B₀ : ℝ}, 1 ≤ b → 0 ≤ c₁ → 0 < cΓ → 0 ≤ M → 0 ≤ B₀ →
    4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∀ (m : ℕ) (B : ℝ), 0 ≤ B → ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w₀ : Fin 2) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide ρ Cend Cz Cs δ q η aIn : ℝ}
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
      ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (t + 1))
        (T.marked X Y (t + 1) m) F (w tag) κ b (infraredScale D.shell (t + 1))
        (infraredScale D.shell (t + 1)))
        (ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t)) := by
  obtain ⟨κ₀, hκ₀, hBirth⟩ := Item5PrimitivePrefix.addressRemainderChange_fixedSourceBirth_env_of_wick D
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨K, hK, hK₁, hBirth⟩ := hBirth κ hκ hκle
  intro b c₁ cΓ M B₀ hb hc₁ hcΓ hM hB₀ hdegree U m B hB
  obtain ⟨Cw, hCw, hWick⟩ :=
    unitSourceWick_positiveBirth_env_of_admissible (D := D) hb hc₁ hcΓ hM hB₀ hdegree m B hB
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hK₁)) hK
  refine ⟨K.toReal * (3 * B + (Cw + Cw)), mul_pos hKpos (by positivity), ?_⟩
  intro P Q k e v w₀ j J F tags κWide τ bWide ρ Cend Cz Cs δ q η aIn a hj hv hτ hrate hδ hq hz hzδ
    hUδ hLam hP hQ hDiff hTagsP hTagsQ t s G P₀ Q₀ X Y keep w T hOrd hPred tag
  have hW := hWick P Q k e v w₀ j J F tags hj hκ.le hτ hrate hδ hq hz hzδ hUδ hLam hP hQ
    hDiff hTagsP hTagsQ hOrd hPred
  have hCosts := (hDiff.2.2.2 t hj).2.1
  have hRatioCost : ‖(Q.history t).2 - (P.history t).2‖ ≤ a t := by
    rw [norm_sub_rev]
    linarith [hCosts, norm_nonneg ((P.history t).1 - (Q.history t).1), norm_nonneg (P.outgoing t - Q.outgoing t)]
  have h := hBirth P₀ Q₀ t m F b τ (keep tag) (zero_lt_one.trans_le hb) hv
    ((hP.2.2.2.2.2.2 t hj).2.1.trans hz) ((hQ.2.2.2.2.2.2 t hj).2.1.trans hz)
    hRatioCost rfl _ _ _ (hPred X (Or.inl rfl) tag m le_rfl) (hW true tag) (hW false tag)
  refine h.of_le (fun _ _ => le_rfl) ?_
  let act := (if tag then q else 1 : ℝ) * G ^ (m + 1)
  have ha := (hDiff.2.2.2 t hj).1
  have hG : 0 ≤ G := by unfold G item5UnitProfile memory; split <;> positivity
  have hact : 0 ≤ act := mul_nonneg (by cases tag <;> simp [hq]) (pow_nonneg hG _)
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
  change K * (ENNReal.ofReal (3 * a t) * ENNReal.ofReal (act * B) + _) ≤ _
  rw [hRatio, hWickSum]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  nth_rw 1 [← ENNReal.ofReal_toReal hK]
  rw [← ENNReal.ofReal_mul hKpos.le]
  apply le_of_eq (congrArg ENNReal.ofReal ?_)
  unfold act
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
