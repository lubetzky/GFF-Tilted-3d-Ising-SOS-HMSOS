-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveBirthEnvelope

import Mathlib.Tactic

/-! # Primitive births in the positive-shell field numerator -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows)

/-- The primitive switch at a positive shell bounds the complete numerator
before the outgoing divisor. Both Wick arity classes retain the same tag
factor, and the constant is chosen before the common cutoff and anchor. -/
theorem sourceFieldMarksAtPin_positiveBirth_le_of_predecessors
    {D : KernelChart} {b c₁ cΓ M Cs B₀ : ℝ} (hb : 1 ≤ b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    let U := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    ∃ Cₘ : ℝ, 0 < Cₘ ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz δ q η aIn : ℝ}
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
      ∀ tag u, item5SourceAddressMassAtPin (fun p =>
        (X.addressFieldMarks Y t p (X.addressRemainder t) (Y.addressRemainder t)
          (X.addressRemainderChange Y t)).cutoffMass F (w tag))
        κ b s (infraredScale D.shell (t + 1)) m u ≤
          ENNReal.ofReal (Cₘ * (if tag then q else 1) * G ^ (m + 1) * a t) := by
  intro U
  obtain ⟨C, hC, hWick⟩ := sourceWick_positiveBirth_env_of_admissible
    (D := D) hb hc₁ hcΓ hM hCs hB₀ hdegree m B hB
  refine ⟨2 * C, mul_pos zero_lt_two hC, ?_⟩
  intro P Q j J F tags κ κWide τ bWide ρ Cend Cz δ q η aIn a hj hκ hτ hrate hδ hq hsmall hzδ
    hUδ hLam hP hQ hDiff hPT hQT t s G X Y keep w T hOrd hPred tag u
  let cap := C * (if tag then q else 1) * G ^ (m + 1) * a t
  have hact : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have ha : 0 ≤ a t := (hDiff.2.2.2 t hj).1
  have hG : 0 ≤ G := by unfold G; positivity
  have hcap : 0 ≤ cap := by unfold cap; positivity
  refine (X.sourceFieldMarksAtPin_le_of_wickEnvelopes Y t m F κ b τ (keep tag)
    (fun _ => ENNReal.ofReal cap) (fun unary =>
      hWick P Q j J F tags hj hκ hτ hrate hδ hq hsmall hzδ hUδ hLam hP hQ hDiff
        hPT hQT hOrd hPred unary tag) u).trans_eq ?_
  rw [← ENNReal.ofReal_add hcap hcap]
  congr 1
  unfold cap
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
