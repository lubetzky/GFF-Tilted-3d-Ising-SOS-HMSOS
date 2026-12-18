-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldInherited
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldPositiveBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldPositiveSide

import Mathlib.Tactic

/-! # The chronological bilinear bound on a positive shell -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (emptyBirthPredecessorRows inheritedSingletonConstant)

/-- On a positive shell, the ordinary and sourced predecessor bounds
control the full chronological bilinear sector. Inherited and current
switches share one constant, and a divisor change is paid out of the
current primitive activity. -/
theorem weightedBilinear_positive_le_of_predecessors
    {D : KernelChart} {b c₁ cΓ M Cs B₀ B : ℝ}
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hCs : 0 ≤ Cs) (hB₀ : 0 ≤ B₀) (hB : 0 ≤ B)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j + 1 ≤ J →
    ∀ (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool)
      {κ κWide τ bWide ρ Cend Cz δ q η aIn : ℝ} {a : ℕ → ℝ},
    0 ≤ κ → 0 ≤ τ → (12 * κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
    0 ≤ δ → 0 ≤ q → Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
    P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
    P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
    P.OrdinaryEndpointBudget κWide bWide J tags q →
    Q.OrdinaryEndpointBudget κWide bWide J tags q →
    let k := j + 1
    let s := infraredScale D.shell k
    let t := infraredScale D.shell (k + 1)
    let G := (2 : ℝ) ^ (η * (k : ℝ))
    let U₀ := B₀ + D.item5OrdinaryBranchLocalConstant b M
    let U := max 1 (max U₀ ((Item5InputComponent.all.card : ℝ) * U₀))
    let old (birth : Option ℕ) := birth.elim P.toPrimitive (P.toPrimitive.replaceBefore Q.toPrimitive)
    let new (birth : Option ℕ) := P.toPrimitive.replaceBefore Q.toPrimitive (birth.elim 0 Nat.succ)
    let activity (flag : Bool) : ℝ := if flag then q else 1
    let changeCost (birth : Option ℕ) := birth.elim aIn a * memory (1 / 4) k (birth.getD 0)
    let select (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (select flag)
    U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
    (∀ birth, birth.getD 0 ≤ k → ∀ Z : Item5PrimitivePrefix D, Z = old birth ∨ Z = new birth →
      ∀ flag, Item5OrdinaryRow.mass (emptyBirthPredecessorRows Z k F τ (select flag)) (12 * κ) b s s ≤
        ENNReal.ofReal (B₀ * (if flag then q else δ))) →
    (∀ birth, birth.getD 0 ≤ k → ∀ Z : Item5PrimitivePrefix D, Z = old birth ∨ Z = new birth →
      ∀ flag, Env (item5RelativeOccurrenceRow (Z.addressRemainder k)
        (D.item5PositiveAddressTransport.remainder Z k 0) F (w flag) (12 * κ) b s s)
        (ENNReal.ofReal (activity flag * G * B))) →
    (∀ birth, birth.getD 0 < k → ∀ flag, Item5OrdinaryRow.mass
        (fun p => ((old birth).addressRemainderChange (new birth) k p.slot).cutoffMass F (w flag))
        (12 * κ) b s s ≤ ENNReal.ofReal (changeCost birth * activity flag * B₀)) →
    (∀ birth, birth.getD 0 < k → ∀ flag, Env
      (item5RelativeOccurrenceRow ((old birth).addressRemainderChange (new birth) k)
        (D.item5PositiveAddressTransport.marked (old birth) (new birth) k 0) F (w flag) (12 * κ) b s s)
      (ENNReal.ofReal (changeCost birth * activity flag * G * B))) →
    ∀ (keep : ∀ o : Item5Observation,
      (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).Ix → Prop)
      (path : ∀ o : Item5Observation,
        (Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).ConnectingSegments),
      (∀ o i, keep o i → select tag
        ((Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).ordinaryEndpoints i)) →
      jointSectorMass (Item5Observation.kernel (fun o =>
        ((Item5Observation.addressChronological P.toPrimitive Q.toPrimitive k o).markedMass
          D F τ (keep o) (path o) : ℂ)) 2) κ b t 2 0 ≤
        ENNReal.ofReal (C * activity tag * G * activities k (1 / 4) aIn a) := by
  obtain ⟨CF, hCF, fresh⟩ := sourceFieldMarksAtPin_positiveBirth_le_of_predecessors
    (D := D) hb hc₁ hcΓ hM hCs hB₀ hdegree 0 B hB
  obtain ⟨CO, hCO, side⟩ := sourceFieldRowsAtPin_positive_le_of_predecessors
    (D := D) hb hc₁ hcΓ hM hCs hB₀ hB hdegree 0
  let lam := c₁ / cΓ
  let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
  let K := max 1 (max B₀ (B + inheritedSingletonConstant b Cs))
  let L := ((ENNReal.ofReal K) ^ (3 : ℕ) * item5SourceAllocationCount lam 0).toReal + 1
  let Cb := max 1 (2 * lam * U ^ 2)
  let CI := (item5SourceUnaryCost cΓ b + Cb) * B + (Cb * B + U * L)
  let A := max CI CF
  let C : ℝ := 6 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * (96 / 95 * A + (96 / 95) ^ 2 * CO)
  have hA : 0 < A := hCF.trans_le (le_max_right ..)
  have hcard : 0 < (Fintype.card (Fin 2 → JetLeg) : ℝ) := by
    letI : Nonempty (Fin 2 → JetLeg) := ⟨fun _ => (0, JetMultiIndex.zero)⟩
    exact_mod_cast Fintype.card_pos (α := Fin 2 → JetLeg)
  refine ⟨C, mul_pos (mul_pos (by norm_num) hcard)
    (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hA) (mul_nonneg (sq_nonneg _) hCO)), ?_⟩
  intro P Q j J hj F tags tag κ κWide τ bWide ρ Cend Cz δ q η aIn a
    hκ hτ hrate hδ hq hz hzδ hP hQ hDiff hPT hQT k s t G U₀ V old new activity changeCost select w
    hVδ hVlam hOrd hSide hMarkOrd hMark keep path hkeep
  have hAct : 0 ≤ activity tag := by cases tag <;> simp [activity, hq]
  have hG : 0 ≤ G := by unfold G; positivity
  have hκ' : 0 ≤ 12 * κ := by positivity
  have hU₁ : 1 ≤ U := le_max_left ..
  have hsmallAt (U' : ℝ) (hU' : U' ≤ V) : U' * δ ≤ 1 ∧ lam * (U' * δ) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hU' hδ
    exact ⟨hh.trans hVδ, (mul_le_mul_of_nonneg_left hh (div_nonneg hc₁ hcΓ.le)).trans hVlam⟩
  obtain ⟨hUδ, hUlam⟩ := hsmallAt U (max_le_max le_rfl (le_max_left ..))
  obtain ⟨hFδ, hFlam⟩ := hsmallAt _ (max_le_max le_rfl (le_max_right U₀ _))
  have hδ₁ : δ ≤ 1 := (le_mul_of_one_le_left hδ hU₁).trans hUδ
  have ha (birth : Option ℕ) (hh : birth.getD 0 ≤ k) : 0 ≤ changeCost birth := by
    have hc : 0 ≤ birth.elim aIn a := by
      cases birth with
      | none => exact hDiff.1
      | some r => exact (hDiff.2.2.2 r (hh.trans hj)).1
    exact mul_nonneg hc (by unfold memory; positivity)
  have hCbd : Cb * δ ≤ Cb := mul_le_of_le_one_right (zero_le_one.trans (le_max_left ..)) hδ₁
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hK₀ : B₀ ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKB (flag : Bool) (_ : ℕ) :
      B + (if flag then 0 else inheritedSingletonConstant b Cs) ≤ K := by
    have hS : 0 ≤ inheritedSingletonConstant b Cs := by unfold inheritedSingletonConstant; positivity
    refine le_trans ?_ ((le_max_right ..).trans (le_max_right ..))
    cases flag <;> simp [hS]
  have inherited (birth : Option ℕ) (hi : birth.getD 0 < k) (u : Pt) :=
    P.sourceFieldMarksAtPin_inherited_le_of_predecessors Q (K := K) (m := 0) hP hκ' hτ hrate hb hc₁ hcΓ hM hCs hδ hq (ha birth hi.le)
      hB₀ hB hB hz hzδ hdegree tags hPT F j hj birth
      (fun l hl => by simpa only [hl, Option.getD_some] using hi)
      (fun _ _ => B) (fun _ _ => B) (fun _ _ _ => hB) (le_max_left ..) hK₀ hK₀
      (fun f o _ => hKB f o) (fun _ _ ho => (Nat.not_lt_zero _ ho).elim)
      hUδ hUlam (hOrd birth hi.le) (fun f => by cases f <;> exact hMarkOrd birth hi _)
      (fun Z hZ f o ho => by
        have he : o = 0 := Nat.le_zero.mp ho
        subst o
        simpa only [zero_add, pow_one] using hSide birth hi.le Z hZ f)
      (fun f o ho => by
        have he : o = 0 := Nat.le_zero.mp ho
        subst o
        simpa only [ite_self, zero_add, pow_one] using hMark birth hi f) tag u
  have current (u : Pt) := fresh P Q j J F tags hj hκ' hτ hrate hδ hq hz hzδ hFδ hFlam hP hQ hDiff hPT hQT
    (hOrd (some k) le_rfl) (fun Z hZ f o ho => by
      have he : o = 0 := Nat.le_zero.mp ho
      subst o
      simpa only [zero_add, pow_one] using hSide (some k) le_rfl Z hZ f) tag u
  let R := P.replaceBefore Q k
  have hR : R.toPrimitive = old (some k) := toPrimitive_replaceBefore P Q k
  have hOld (u : Pt) := side R j J F tags hj hκ' hτ hrate hδ hq hz hzδ
    (admissible_replaceBefore hP hQ k) (ordinaryEndpointBudget_replaceBefore hPT hQT k)
    hUδ hUlam
    (fun f => by
      rw [hR]
      exact hOrd (some k) le_rfl (old (some k)) (.inl rfl) f)
    (fun o ho f => by
      have he : o = 0 := Nat.le_zero.mp ho
      subst o
      rw [hR]
      simpa only [zero_add, pow_one] using hSide (some k) le_rfl (old (some k)) (.inl rfl) f) tag u
  let sideMass (Z : Item5PrimitivePrefix D) (u : Pt) :=
    item5SourceAddressMassAtPin (fun p => (Z.addressFieldRows k p (Z.addressRemainder k)).cutoffMass F (w tag))
      (12 * κ) b s t 0 u
  have hOldBound (u : Pt) : sideMass (old (some k)) u ≤ ENNReal.ofReal (CO * activity tag * G) := by
    rw [← hR]
    have hG₁ : G ^ (0 + 1 : ℕ) = G := pow_one G
    have h := hOld u
    change sideMass R.toPrimitive u ≤ ENNReal.ofReal (CO * activity tag * G ^ (0 + 1 : ℕ)) at h
    rwa [hG₁] at h
  have h := P.weightedBilinear_le_of_pinnedFieldBounds Q hP hQ hDiff hz hκ (zero_lt_one.trans_le hb)
    hτ (mul_nonneg hA.le hAct) (mul_nonneg hCO hAct) k hj F (select tag)
  refine (h ?_ ?_ keep path hkeep).trans_eq (congrArg ENNReal.ofReal ?_)
  · intro i u
    let numeratorMass (birth : Option ℕ) :=
      item5SourceAddressMassAtPin (fun p =>
        ((old birth).addressFieldMarks (new birth) k p ((old birth).addressRemainder k)
          ((new birth).addressRemainder k) ((old birth).addressRemainderChange (new birth) k)).cutoffMass F (w tag))
        (12 * κ) b s t 0 u
    have bound (birth : Option ℕ) (hi : birth.getD 0 < k) :
        numeratorMass birth ≤ ENNReal.ofReal (A * activity tag * G * changeCost birth) := by
      refine (inherited birth hi u).trans (ENNReal.ofReal_le_ofReal ?_)
      have he : (if tag then B else B) = B := by cases tag <;> rfl
      have hExtra : (if tag then Cb * B + U * L else L) ≤ Cb * B + U * L := by
        cases tag
        · exact (le_mul_of_one_le_left hL hU₁).trans (le_add_of_nonneg_left (by positivity))
        · exact le_rfl
      simp only [he, zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((add_le_add (mul_le_mul_of_nonneg_right (add_le_add (le_refl (item5SourceUnaryCost cΓ b)) hCbd) hB) hExtra).trans (le_max_left ..))
        hAct) hG) (ha birth hi.le)
    cases i with
    | none => exact bound none (Nat.succ_pos j)
    | some l =>
      obtain hl | hl := eq_or_lt_of_le (Nat.le_of_lt_succ l.isLt)
      · have hM : memory (1 / 4) k k = 1 := by simp [memory]
        have hcur := current u
        simp only [zero_add, pow_one] at hcur
        have hbound : CF * activity tag * G * a k ≤ A * activity tag * G * a k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right CI CF) hAct) hG) (hDiff.2.2.2 k hj).1
        simpa only [Option.elim, Option.map, Option.getD_some, hl, hM, mul_one] using
          hcur.trans (ENNReal.ofReal_le_ofReal hbound)
      · exact bound (some l.val) hl
  · intro i hi u
    change sideMass (P.toPrimitive.replaceBefore Q.toPrimitive i.val) u ≤ ENNReal.ofReal (CO * activity tag * G)
    rw [hi]
    exact hOldBound u
  · unfold C
    ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
