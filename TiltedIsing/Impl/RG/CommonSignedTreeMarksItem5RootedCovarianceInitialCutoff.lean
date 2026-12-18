-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceCountedCutoff

import Mathlib.Tactic

/-! # The branching covariance birth on the original initial cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem le_sum_const_at {I : Type*} [Fintype I] (i : I) (v : ENNReal) :
    v ≤ ∑ _ : I, v :=
  Finset.single_le_sum (f := fun _ : I => v) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- At shell zero the ordered allocations of the line and residual-entry
births cost only the paid endpoint budgets. The ordinary smallness tests
involve the fixed component count. Both tag selections use one constant
at the given source order, including a zero required activity. -/
theorem sourceWickCovariance_zero_env_of_endpointBounds
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ) (hCend : 0 ≤ Cend)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (X Y : Item5PrescribedExpansion D)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ δ q activity : ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
      (hδ : 0 ≤ δ) (hq : 0 ≤ q) (ha : 0 ≤ activity)
      (hδ₁ : (Item5InputComponent.all.card : ℝ) * δ ≤ 1)
      (hsmall : c₁ / cΓ * ((Item5InputComponent.all.card : ℝ) * δ) ≤ 1)
      (htX : D.item5ShellControl 0 (X.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htY : D.item5ShellControl 0 (Y.oldPair 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htXY : X.RelativePairing Y 0 ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M activity)
      (hzX : (X.history 0).2 = 0) (hzY : (Y.history 0).2 = 0)
      (hY : SourceTranslation D.p Y.initial)
      (hcap : item5EndpointMass (Item5Expansion.positiveWords Y.initial) κWide b
        (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal Cend)
      (hOrd : wickJoinedNormAt Y.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
      (hTagged : none ∈ tags →
        wickJoinedNormAt Y.ordinary κWide b (infraredScale D.shell 0) ≤ ENNReal.ofReal q),
      let old := X.toPrimitive.replaceBefore Y.toPrimitive 0
      let new := X.toPrimitive.replaceBefore Y.toPrimitive 1
      let s := infraredScale D.shell 0
      let A := old.sourceWickAddresses new 0 false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new 0 false (v.1.atAnchor 0) v.2 ≠ .child
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag, Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (D.item5PositiveAddressTransport.wick old new 0 false m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s (infraredScale D.shell 1) u v else 0)
        (ENNReal.ofReal (C * (if tag then q else 1) * activity)) := by
  obtain ⟨C₀, hC₀, hcount⟩ := sourceWickCovariance_env_of_countedColorSlices
    (zero_lt_one.trans_le hb) hΓ hdegree
  let k : ℝ := Item5InputComponent.all.card
  let G := max 1 (k * Cend) * ρ⁻¹
  let S := ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)
  have hS : S < ⊤ := item5_covarianceBirth_allocationConstant_lt_top (m + 1)
  let L := C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1) * S.toReal
  let C := max 1 k * G ^ (m + 1) * L + 1
  have hk : 0 ≤ k := by unfold k; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro D X Y F tags κ κWide τ δ q activity hκ hτ hwide hδ hq ha hδ₁ hsmall htX htY htXY
    hzX hzY hY hcap hOrd hTagged old new s A covariance keep tag
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  let l {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) i := (item5AllocationSlots owner i).length
  let budget {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) (a : Bool) i :=
    if l owner i = 0 then (if keep a [none] then wickJoinedNormAt Y.ordinary κWide b s else 0)
    else if keep a [] then ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ l owner i) else 0
  have hlabels (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent) :=
    covarianceColor_zero_env_of_endpointBounds X Y word hw owner c F tags hκ hτ
      (zero_lt_one.trans_le hb) hρ hwide htX htY htXY h₁ hΓ hM ha hzX hzY hY hcap
  choose B hB hrows using hlabels
  let B' (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (p : Fin (r + 2))
      (c : Fin (r + 2) → Item5InputComponent) (i : Fin (r + 2)) := B r owner c (tag && (i == p)) i
  let Q : ℝ := if tag then k * q else 1
  have hQ : 0 ≤ Q := by unfold Q; split <;> positivity
  have hkc : ENNReal.ofReal k = (Item5InputComponent.all.card : ENNReal) := ENNReal.ofReal_natCast _
  have hEstimate := hcount old new 0 m word hw pivot F κ τ c₁ (k * δ)
    (ENNReal.ofReal G) (ENNReal.ofReal Q) (ENNReal.ofReal activity)
    (keep tag) h₁ (mul_nonneg hk hδ) hδ₁ hsmall ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top B'
  refine (hEstimate ?_ ?_).of_le (fun _ _ => le_rfl) ?_
  · intro r owner p c i
    have hsum : (∑' n, ∑ x, B' r owner p c i n x) ≤ budget owner (tag && (i == p)) i :=
      hB r owner c (tag && (i == p)) i
    have hword : (subword word (owner ∘ Fin.cast hw) i).length = l owner i := by
      rw [item5_subword_eq_allocationSlots, List.length_map]
      let E : {t : Fin word.length // (owner ∘ Fin.cast hw) t = i} ≃
          {t : Fin (m + 1) // owner t = i} :=
        (finCongr hw).subtypeEquivOfSubtype (p := fun t => owner t = i)
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (((item5AllocationSlotsEquiv (owner ∘ Fin.cast hw) i).trans E).trans
          (item5AllocationSlotsEquiv owner i).symm)
    refine (mul_le_mul_right hsum _).trans ?_
    rw [← hkc, hword]
    by_cases he : l owner i = 0
    · simp only [budget, he, ite_true, pow_zero, mul_one]
      by_cases ht : keep (tag && (i == p)) [none]
      · rw [ite_eq_left ht]
        by_cases hp : i = p
        · subst i
          simp only [beq_self_eq_true, Bool.and_true, ite_true]
          cases tag with
          | false =>
            refine (mul_le_mul_right hOrd _).trans ?_
            rw [← ENNReal.ofReal_mul hk]
            exact ENNReal.ofReal_le_ofReal hδ₁
          | true =>
            rw [show ENNReal.ofReal Q = ENNReal.ofReal (k * q) from rfl,
              ENNReal.ofReal_mul hk]
            have ht' : none ∈ tags := by simpa [keep] using ht
            exact mul_le_mul_right (hTagged ht') _
        · rw [ite_eq_right hp, ENNReal.ofReal_mul hk]
          exact mul_le_mul_right hOrd _
      · rw [ite_eq_right ht, mul_zero]
        exact zero_le
    · simp only [budget, he, ite_false]
      by_cases ht : keep (tag && (i == p)) []
      · rw [ite_eq_left ht]
        have hprovider : (if i = p then ENNReal.ofReal Q else 1) = 1 := by
          by_cases hp : i = p
          · subst i
            have htag : tag = false := by simpa [keep] using ht
            simp [htag, Q]
          · exact ite_eq_right hp
        rw [hprovider, one_mul]
        have hdiv : ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ l owner i) =
            ENNReal.ofReal (Cend * (ρ⁻¹) ^ l owner i) := by
          rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (pow_pos hρ _), ← inv_pow,
            ENNReal.ofReal_mul hCend]
        rw [hdiv, ← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_pow hG]
        apply ENNReal.ofReal_le_ofReal
        unfold G
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_max_right 1 (k * Cend)).trans (le_self_pow₀ (le_max_left ..) he))
          (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      · rw [ite_eq_right ht, mul_zero]
        exact zero_le
  · intro r owner c d
    obtain ⟨h₀, h₁'⟩ := hrows r owner c d (pivot r d)
    cases tag
    · refine h₀.of_le (fun _ _ => le_rfl) ?_
      refine (le_sum_const_at (0 : Fin (r + 2)) _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro p _
      simp only [B', Bool.false_and]
      by_cases hp : r + 1 ≤ d.pairs <;> simp only [hp, ite_true, ite_false, zero_mul]
      ac_rfl
    · refine h₁'.of_le (fun _ _ => le_rfl) ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      simp only [B', Bool.true_and]
      by_cases hp : r + 1 ≤ d.pairs <;> simp only [hp, ite_true, ite_false, zero_mul]
      all_goals exact le_of_eq (by ac_rfl)
  · rw [hw]
    change ENNReal.ofReal Q * ENNReal.ofReal activity * (ENNReal.ofReal G ^ (m + 1) *
      (ENNReal.ofReal (C₀ * (max 1 (c₁ / cΓ)) ^ (m + 1)) * S)) ≤ _
    rw [← ENNReal.ofReal_toReal hS.ne, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * _),
      ← ENNReal.ofReal_pow hG, ← ENNReal.ofReal_mul (pow_nonneg hG _),
      ← ENNReal.ofReal_mul hQ, ← ENNReal.ofReal_mul (mul_nonneg hQ ha)]
    apply ENNReal.ofReal_le_ofReal
    change Q * activity * (G ^ (m + 1) * L) ≤ _
    have hq' : Q ≤ max 1 k * (if tag then q else 1) := by
      cases tag
      · simpa [Q] using le_max_left 1 k
      · exact mul_le_mul_of_nonneg_right (le_max_right 1 k) hq
    calc
      _ ≤ max 1 k * (if tag then q else 1) * activity * (G ^ (m + 1) * L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' ha) (by positivity)
      _ = (C - 1) * (if tag then q else 1) * activity := by unfold C; ring
      _ ≤ C * (if tag then q else 1) * activity := by gcongr <;> first | positivity | linarith

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
