-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearChronological
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialEndpointWick

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthInitialEnvelope
import Mathlib.Tactic

/-! # Initial marked field masses on the original cutoff -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Both chronological switches at shell zero have one marked field cap
at each positive source order. The estimate retains any required distinct
ordinary endpoint, and its constant is uniform in the physical anchor. -/
theorem sourceFieldMarksAtPin_zero_le_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hCend : 0 ≤ Cend)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 → Cz * δ ^ 2 ≤ 1 / 96 →
      (Item5InputComponent.all.card : ℝ) * δ ≤ 1 →
      c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      ∀ birth : Option ℕ, birth.getD 0 ≤ 0 →
      let X := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag u, item5SourceAddressMassAtPin (fun p =>
        (X.addressFieldMarks Y 0 p (X.addressRemainder 0) (Y.addressRemainder 0)
          (X.addressRemainderChange Y 0)).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)))
        κ b (infraredScale D.shell 0) (infraredScale D.shell 1) m u ≤
          ENNReal.ofReal (C * (if tag then q else 1) * birth.elim aIn a) := by
  obtain ⟨Ce, hCe, endpoint⟩ :=
    sourceWick_initialEndpoint_env_of_admissible (Cend := Cend) hb h₁ hΓ hM hρ hdegree m
  obtain ⟨Ci, hCi, initial⟩ :=
    sourceWick_initialBirth_env_of_admissible hb h₁ hΓ hM hρ hCend hdegree m
  let maxC := max Ce Ci
  refine ⟨2 * maxC, mul_pos zero_lt_two (hCe.trans_le (le_max_left ..)), ?_⟩
  intro D P Q J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall
    hz hδc hδlc hP hQ hDiff hPT hQT birth hj X Y keep tag u
  let act : ℝ := if tag then q else 1
  have hact : 0 ≤ act := by cases tag <;> simp [act, hq]
  have hcost : 0 ≤ birth.elim aIn a := by
    cases birth with
    | none => exact hDiff.1
    | some k => exact (hDiff.2.2.2 k ((Nat.le_zero.mp hj).le.trans (Nat.zero_le J))).1
  let cap := ENNReal.ofReal (maxC * act * birth.elim aIn a)
  have raiseCap {A : ℝ} (hA : A ≤ maxC) :
      ENNReal.ofReal (A * act * birth.elim aIn a) ≤ cap :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hact) hcost)
  have hW (flag : Bool) : Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 flag)
      (D.item5PositiveAddressTransport.wick X Y 0 flag m) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b
      (infraredScale D.shell 0) (infraredScale D.shell 1)) cap := by
    cases birth with
    | none =>
      exact (endpoint P Q J F tags hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hQ hDiff hPT hQT
        flag tag).of_le (fun _ _ => le_rfl) (raiseCap (le_max_left ..))
    | some k =>
      have hk : k = 0 := Nat.le_zero.mp hj
      subst k
      exact (initial P Q J F tags hκ hτ hwide hrate hbb hδ hq hz hδc hδlc hP hQ hDiff hQT
        flag tag).of_le (fun _ _ => le_rfl) (raiseCap (le_max_right ..))
  refine (X.sourceFieldMarksAtPin_le_of_wickEnvelopes Y 0 m F κ b τ (keep tag)
    (fun _ => cap) hW u).trans_eq ?_
  have hcap : 0 ≤ maxC * act * birth.elim aIn a :=
    mul_nonneg (mul_nonneg (hCe.le.trans (le_max_left ..)) hact) hcost
  rw [← ENNReal.ofReal_add hcap hcap]
  congr 1
  change maxC * act * birth.elim aIn a + maxC * act * birth.elim aIn a =
    2 * maxC * act * birth.elim aIn a
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
