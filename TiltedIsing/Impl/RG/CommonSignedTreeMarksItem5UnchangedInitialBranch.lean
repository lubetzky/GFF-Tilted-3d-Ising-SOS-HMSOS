-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnchangedInitialAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchSeries

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities
import Mathlib.Tactic

/-! # The full untouched initial branch on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (allocationLength_eq_zero_of_full untouchedBranchSeries_le_of_activityArrays)

/-- The initial branch prices the tagged ordinary endpoint even at zero
activity. Its source-radius factor is paid once for each allocated source. -/
theorem untouchedWickBranch_initial_env_of_endpointMass {D : KernelChart} {m : ℕ}
    (X : Item5PrimitivePrefix D) (hz : (X.history 0).2 = 0)
    (hX : SourceTranslation D.p X.initial)
    (word : SourceWord) (hw : word.length = m + 1)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b ρ c₁ cΓ M δ q Cend : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hρ : 0 < ρ)
    (hwide : κ + 12 * τ ≤ κWide)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : c₁ / cΓ * δ ≤ 1)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let lam := c₁ / cΓ
    let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
    let S := ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ →
    (none ∈ tags → wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q) →
    item5EndpointMass (Item5Expansion.positiveWords X.initial) κWide b s ρ ≤ ENNReal.ofReal Cend →
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    ∀ tag, Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 m) F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s t)
      ((if tag then ENNReal.ofReal q else 1) * G ^ (m + 1) *
        ((if tag then ENNReal.ofReal (2 * lam) else ENNReal.ofReal (2 * lam * δ)) + S)) := by
  intro s t lam G S hOrd hTag hEnd keep tag
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) :=
    (item5AllocationSlots owner i).length
  let A r owner z i := initialChildCap ρ (ENNReal.ofReal δ) (ENNReal.ofReal q)
    (ENNReal.ofReal Cend) tags z (l r owner i)
  let B r owner z i := ∑ c ∈ Item5InputComponent.all, A r owner z i c
  have hchild r owner z i :
      B r owner z i ≤ if l r owner i = 0 then (if z then ENNReal.ofReal q else ENNReal.ofReal δ)
        else if z then 0 else G ^ l r owner i := by
    have hsum : B r owner z i = A r owner z i .regular := by
      unfold B
      rw [Finset.sum_eq_single_of_mem .regular (by simp [Item5InputComponent.all])]
      intro c _ hc
      simp only [A, initialChildCap, hc, ite_false]
    rw [hsum]
    by_cases hl : l r owner i = 0
    · cases z <;> by_cases ht : none ∈ tags <;> simp [A, initialChildCap, hl, ht]
    · cases z
      · simp only [A, initialChildCap, hl, ite_false, ite_true, eq_self, Bool.false_eq_true]
        have hG : G ^ l r owner i =
            ENNReal.ofReal (max 1 Cend ^ l r owner i) * (ENNReal.ofReal (ρ ^ l r owner i))⁻¹ := by
          unfold G
          rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
            inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hρ _)]
        rw [div_eq_mul_inv, hG]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          ((le_max_right ..).trans (le_self_pow₀ (le_max_left ..) hl))) _
      · simp [A, initialChildCap, hl]
  have hfull r owner i (h : l r owner (owner 0) = m + 1) :
      B r owner false i ≤ (if i = owner 0 then G ^ (m + 1) * ENNReal.ofReal 1 else ENNReal.ofReal δ) ∧
      B r owner true i ≤ ENNReal.ofReal q * (if i = owner 0 then G ^ (m + 1) * ENNReal.ofReal 0 else 1) := by
    by_cases hi : i = owner 0
    · subst i
      exact ⟨by simpa [h] using hchild r owner false (owner 0),
        by simpa [h] using hchild r owner true (owner 0)⟩
    · have he : l r owner i = 0 := allocationLength_eq_zero_of_full owner h hi
      exact ⟨by simpa [he, hi] using hchild r owner false i,
        by simpa [he, hi] using hchild r owner true i⟩
  have hlower r owner p i (_ : l r owner (owner 0) < m + 1) :
      B r owner (if tag then i == p else false) i ≤
        (if tag = true ∧ i = p then ENNReal.ofReal q else 1) * G ^ l r owner i *
        (if i ≠ owner 0 ∧ i ≠ p ∧ l r owner i = 0 then ENNReal.ofReal δ else 1) := by
    refine (hchild r owner (if tag then i == p else false) i).trans ?_
    by_cases hzero : l r owner i = 0
    · by_cases hi : i = owner 0
      · subst i
        have hm := item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩
        rw [List.length_eq_zero_iff.mp hzero] at hm
        exact (List.not_mem_nil hm).elim
      · by_cases hp : i = p
        · subst p
          cases tag <;> simp [hzero, hi, ENNReal.ofReal_le_one.mpr hδ₁]
        · cases tag <;> simp [hzero, hi, hp, beq_iff_eq]
    · by_cases hp : i = p
      · subst p
        cases tag <;> simp [hzero]
      · cases tag <;> simp [hzero, hp, beq_iff_eq]
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  refine (Item5UntouchedRootedColumn.original_env_of_fixedAllocation_products X 0 m pivot word hw
    lam tag F w κ b s t A ?_).of_le (fun _ _ => le_rfl) ?_
  · intro r owner c
    have h := untouchedInitialAllocation_env_of_endpointMass X hz hX word hw pivot owner c F tags
      hκ hτ hb hρ hwide hc₁ hcΓ hM hreserve hg hOrd hTag hEnd
    cases tag
    · exact h.1
    · exact h.2
  · have h := untouchedBranchSeries_le_of_activityArrays word hw lam δ 1 0 tag
      (div_nonneg hc₁ hcΓ.le) hδ hδ₁ zero_le_one le_rfl hsmall 1 G (ENNReal.ofReal q) le_rfl
      B hfull hlower
    simpa only [mul_one, mul_zero, zero_add, one_pow, one_mul] using h

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
