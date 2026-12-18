-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor

import Mathlib.Tactic

/-! # One-sided field masses at a positive shell -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- A common predecessor cap for all allocated orders bounds the old
field row on the original cutoff. This is the coefficient of the positive
shell's outgoing divisor change. -/
theorem sourceFieldRowsAtPin_positive_le_of_predecessors
    {D : KernelChart} {b c₁ cΓ M Cs B₀ B : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B) (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P : Item5PrescribedExpansion D) (j J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide ρ Cend Cz δ q η : ℝ},
      j + 1 ≤ J → 0 ≤ κ → 0 ≤ τ → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
      0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let n := j + 1
      let s := infraredScale D.shell n
      let t := infraredScale D.shell (n + 1)
      let G := (2 : ℝ) ^ (η * (n : ℝ))
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
      let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
      U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
      (∀ tag, Item5OrdinaryRow.mass
        (fun r => (X.addressRemainder n r.slot).cutoffMass F (w tag)) κ b s s ≤
          ENNReal.ofReal (B₀ * (if tag then q else δ))) →
      (∀ o ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n o) F (w tag) κ b s s)
        (ENNReal.ofReal ((if tag then q else 1) * G ^ (o + 1) * B))) →
      ∀ tag u, item5SourceAddressMassAtPin
        (fun p => (X.addressFieldRows n p (X.addressRemainder n)).cutoffMass F (w tag))
        κ b s t m u ≤ ENNReal.ofReal (C * (if tag then q else 1) * G ^ (m + 1)) := by
  let lam := c₁ / cΓ
  let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
  let E := max 1 (B + inheritedSingletonConstant b Cs)
  let K := ENNReal.ofReal E
  let D₁ := ENNReal.ofReal (4 * lam * E) + K ^ (m + 3) * item5SourceAllocationCount lam m
  let C := ENNReal.ofReal (item5SourceUnaryCost cΓ b) * ENNReal.ofReal B +
    ENNReal.ofReal U * D₁
  have hE : 0 ≤ E := zero_le_one.trans (le_max_left ..)
  have hK : 1 ≤ K := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left ..)
  have hU : 1 ≤ U := le_max_left ..
  have hC : C < ⊤ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩)⟩
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (item5SourceAllocationCount_lt_top lam m)
  have hsingle : 0 ≤ inheritedSingletonConstant b Cs := by unfold inheritedSingletonConstant; positivity
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have hB' : ENNReal.ofReal B ≤ K := ENNReal.ofReal_le_ofReal
    ((le_add_of_nonneg_right hsingle).trans (le_max_right ..))
  refine ⟨C.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro P j J F tags κ κWide τ bWide ρ Cend Cz δ q η hj hκ hτ hrate hδ hq hsmall hzδ hP hTag
    X n s t G keep w U' hUδ hLam hOrd hSide tag u
  let A (tag : Bool) := ENNReal.ofReal (if tag then q else 1)
  let grow := ENNReal.ofReal G
  have hkeep (tag : Bool) :
      (if tag then fun ts : List (Option ℕ) => ∃ v ∈ ts, v ∈ tags else fun _ => True) = keep tag := by
    cases tag <;> simp [keep]
  have hA (z : Bool) : (if z then ENNReal.ofReal q else 1) = A z := by cases z <;> simp [A]
  have hPred (o : ℕ) (ho : o ≤ m) (z : Bool) :
      Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n o) F (w z) κ b s s)
        (A z * grow ^ (o + 1) * ENNReal.ofReal B) := by
    have hG : 0 ≤ G := by unfold G; positivity
    have ha : 0 ≤ (if z then q else 1 : ℝ) := by cases z <;> simp [hq]
    rw [← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity)]
    exact hSide o ho z
  have hSingle' (p : Prop) [Decidable p] :
      ENNReal.ofReal B + (if p then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ K := by
    split
    · rw [← ENNReal.ofReal_add hB hsingle]
      exact ENNReal.ofReal_le_ofReal (le_max_right ..)
    · simpa only [add_zero] using hB'
  have hW := P.sourceWick_sideEnv_of_admissible hP tags hTag hκ hτ hrate hb hc₁ hcΓ hM hCs
    hδ hq hB₀ hsmall hzδ hdegree F j hj (fun _ _ => ENNReal.ofReal B) hK ENNReal.ofReal_lt_top hE hE
    (fun _ _ _ => hSingle' _) ⟨hSingle' _, hB'⟩ hUδ hLam
    (fun z => by simpa only [hkeep z] using hOrd z)
    (fun o ho z => by simpa only [hkeep z, hA z] using hPred o ho z) tag
  simp only [hkeep tag, hA tag] at hW
  refine (item5SourceAddressMassAtPin_le_of_occurrenceEnvelope _ _ F (w tag) κ b s t u hW).trans ?_
  have hdiag :
      (if tag then ENNReal.ofReal (2 * lam * (U * δ * E + E))
        else ENNReal.ofReal (2 * lam * (U * δ) * E)) ≤ ENNReal.ofReal (4 * lam * E) := by
    have hUE : U * δ * E ≤ E := mul_le_of_le_one_left hE hUδ
    apply le_trans (b := ENNReal.ofReal (2 * lam * (E + E)))
    · cases tag
      · exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; gcongr; linarith only [hUE, hE])
      · exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (add_le_add hUE le_rfl) (by positivity))
    · exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have htag : (if tag then ENNReal.ofReal (U * q) else 1) ≤ A tag * ENNReal.ofReal U := by
    cases tag
    · simpa [A] using (show 1 ≤ ENNReal.ofReal U from
        ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hU)
    · simp only [A, ite_true]
      rw [← ENNReal.ofReal_mul hq, mul_comm U q]
  have hCprod :
      ENNReal.ofReal C.toReal * (A tag * grow ^ (m + 1)) =
        ENNReal.ofReal (C.toReal * (if tag then q else 1) * G ^ (m + 1)) := by
    have ha : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
    have hG : 0 ≤ G := by unfold G; positivity
    unfold A grow
    rw [← ENNReal.ofReal_pow hG, ← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ha)]
  rw [← hCprod, ENNReal.ofReal_toReal hC.ne]
  refine (add_le_add le_rfl (mul_le_mul'
    (mul_le_mul_left htag (grow ^ (m + 1))) (add_le_add hdiag le_rfl))).trans_eq ?_
  change ENNReal.ofReal (item5SourceUnaryCost cΓ b) * (A tag * grow ^ (m + 1) * ENNReal.ofReal B) +
      ((A tag * ENNReal.ofReal U) * grow ^ (m + 1)) * D₁ = C * (A tag * grow ^ (m + 1))
  unfold C
  rw [add_mul]
  ac_rfl

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
