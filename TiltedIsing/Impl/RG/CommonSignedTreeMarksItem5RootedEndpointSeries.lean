-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedSeriesBudget

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import TiltedIsing.Impl.RG.CommonSignedTreeMarksEndpointSeed
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilMass
import Mathlib.Tactic

/-! # Summation of the original branching cutoff at the endpoint switch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem initialEndpointChildCap_le {r : ℕ} (k i : Fin r) (l : ℕ) (tag : Bool)
    (tags : Set (Option ℕ)) {ρ δ q Cend aIn : ℝ} (hρ : 0 < ρ) :
    let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
    let keep (ts : List (Option ℕ)) := tag = true → ∃ v ∈ ts, v ∈ tags
    initialEndpointChildCap k i l ρ (ENNReal.ofReal δ) (ENNReal.ofReal q)
      (ENNReal.ofReal Cend) (ENNReal.ofReal aIn) keep ≤
      if i = k then (if tag then 0 else ENNReal.ofReal aIn * G ^ l)
      else if l = 0 then (if tag then ENNReal.ofReal q else ENNReal.ofReal δ)
      else if tag then 0 else G ^ l := by
  intro G keep
  have hG : G ^ l = ENNReal.ofReal (max 1 Cend ^ l) * (ENNReal.ofReal (ρ ^ l))⁻¹ := by
    unfold G
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
      inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos hρ _)]
  have hcost : ENNReal.ofReal aIn / ENNReal.ofReal (ρ ^ l) ≤ ENNReal.ofReal aIn * G ^ l := by
    have hpow : (1 : ENNReal) ≤ ENNReal.ofReal (max 1 Cend ^ l) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_max_left ..))
    rw [div_eq_mul_inv, hG, ← mul_assoc]
    have hle : ENNReal.ofReal aIn ≤ ENNReal.ofReal aIn * ENNReal.ofReal (max 1 Cend ^ l) := by
      simpa only [mul_one] using mul_le_mul_right hpow (ENNReal.ofReal aIn)
    exact mul_le_mul_left hle _
  have hsource (hl : l ≠ 0) : ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ l) ≤ G ^ l := by
    rw [div_eq_mul_inv, hG]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((le_max_right ..).trans (le_self_pow₀ (le_max_left ..) hl))) _
  by_cases hi : i = k
  · rw [ite_eq_left hi]
    cases tag
    · by_cases hl : l = 0
      · simp [initialEndpointChildCap, keep, hi, hl]
      · simpa [initialEndpointChildCap, keep, hi, hl] using hcost
    · simp [initialEndpointChildCap, keep, hi]
  · rw [ite_eq_right hi]
    cases tag <;> by_cases hl : l = 0
    · simp [initialEndpointChildCap, keep, hi, hl]
    · simpa [initialEndpointChildCap, keep, hi, hl] using hsource hl
    · simp only [initialEndpointChildCap, hi, hl, ite_true, ite_false, keep, true_implies,
        List.not_mem_nil, false_and, exists_false]
      split <;> simp
    · simp [initialEndpointChildCap, keep, hl]

private theorem initialEndpointBranchSeries_le {m : ℕ} (word : SourceWord)
    (hw : word.length = m + 1) (lam : ℝ) (hlam : 0 ≤ lam)
    {ρ δ q Cend aIn : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hsmall : lam * δ ≤ 1) (tags : Set (Option ℕ)) (tag : Bool) :
    let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
    let S := ENNReal.ofReal ((max 1 lam) ^ (word.length + 1)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)
    let keep (z : Bool) (ts : List (Option ℕ)) := z = true → ∃ v ∈ ts, v ∈ tags
    let B (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) k z i :=
      initialEndpointChildCap k i (item5AllocationSlots owner i).length ρ
        (ENNReal.ofReal δ) (ENNReal.ofReal q) (ENNReal.ofReal Cend) (ENNReal.ofReal aIn) (keep z)
    inheritedBranchSeries word hw lam tag B ≤
      (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal aIn *
        (G ^ (m + 1) * (ENNReal.ofReal (2 * lam) + S)) := by
  intro G S keep B
  let d := ENNReal.ofReal aIn
  let Q := ENNReal.ofReal q
  have hchild (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2)) (z : Bool)
      (i : Fin (r + 2)) :
      B r owner k z i ≤
        if i = k then (if z then 0 else d * G ^ (item5AllocationSlots owner i).length)
        else if (item5AllocationSlots owner i).length = 0 then (if z then Q else ENNReal.ofReal δ)
        else if z then 0 else G ^ (item5AllocationSlots owner i).length :=
    initialEndpointChildCap_le k i (item5AllocationSlots owner i).length z tags hρ
  have hfull r owner k i (h : (item5AllocationSlots owner k).length = m + 1) :
      B r owner k false i ≤ (if i = k then d * G ^ (m + 1) * ENNReal.ofReal 1 else ENNReal.ofReal δ) ∧
      B r owner k true i ≤ Q * (if i = k then d * G ^ (m + 1) * ENNReal.ofReal 0 else 1) := by
    by_cases hi : i = k
    · subst i
      exact ⟨by simpa only [ite_true, h, Bool.false_eq_true, ite_false, ENNReal.ofReal_one, mul_one] using hchild r owner k false k, by
        simpa only [ite_true, ENNReal.ofReal_zero, mul_zero] using hchild r owner k true k⟩
    · have hl := allocationLength_eq_zero_of_full owner h hi
      exact ⟨by simpa only [hi, ite_false, hl, ite_true, Bool.false_eq_true] using hchild r owner k false i, by
        simpa only [hi, ite_false, hl, ite_true, mul_one] using hchild r owner k true i⟩
  have hlower r owner k p i (_ : (item5AllocationSlots owner k).length < m + 1) :
      B r owner k (if tag then i == p else false) i ≤
        (if i = k then d else 1) * (if tag = true ∧ i = p then Q else 1) *
          G ^ (item5AllocationSlots owner i).length *
          (if i ≠ k ∧ i ≠ p ∧ (item5AllocationSlots owner i).length = 0
            then ENNReal.ofReal δ else 1) := by
    refine (hchild r owner k (if tag then i == p else false) i).trans ?_
    by_cases hp : i = p
    · subst p
      by_cases hik : i = k <;> by_cases hl : (item5AllocationSlots owner i).length = 0 <;>
        cases tag <;> simp [hik, hl, ENNReal.ofReal_le_one.mpr hδ₁]
    · have hbeq : (i == p) = false := beq_eq_false_iff_ne.mpr hp
      by_cases hik : i = k
      · have hkp : k ≠ p := fun h => hp (hik.trans h)
        by_cases hl : (item5AllocationSlots owner i).length = 0 <;>
          cases tag <;> simp [hik, hp, hkp, hbeq, hl]
      · by_cases hl : (item5AllocationSlots owner i).length = 0 <;>
          cases tag <;> simp [hik, hp, hbeq, hl]
  have h := inheritedBranchSeries_le_of_activityArrays word hw lam δ 1 0 tag hlam hδ hδ₁
    zero_le_one le_rfl hsmall (1 : ENNReal) G Q d le_rfl B hfull hlower
  have hcap : (if tag then ENNReal.ofReal (2 * lam * (δ * 0 + 1))
      else ENNReal.ofReal (2 * lam * δ)) ≤ ENNReal.ofReal (2 * lam) := by
    cases tag
    · exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hδ₁)
    · simp
  calc
    _ ≤ (if tag then Q else 1) * (d * G ^ (m + 1)) *
        (ENNReal.ofReal (2 * lam) + S) := by
      refine h.trans ?_
      simpa only [S, one_pow, one_mul, mul_one] using
        (mul_le_mul_right (add_le_add hcap (le_refl S)) ((if tag then Q else 1) * (d * G ^ (m + 1))))
    _ = _ := by unfold d Q; ac_rfl

/-- Bound the whole shell-zero branching sector of the endpoint switch
on its original cutoff. The absolute row is taken after the complete Wick
factor, and the second activity is paid by an untouched ordinary child. -/
theorem sourceWickBranch_initialEndpoint_env_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η aIn : ℝ}
      {a : ℕ → ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      Q.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let Y := X.replaceBefore Q.toPrimitive 0
      let s := infraredScale D.shell 0
      let T := D.item5PositiveAddressTransport
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag, Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y 0 false)
        (T.wick X Y 0 false m) F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s
        (infraredScale D.shell 1)) (ENNReal.ofReal (C * (if tag then q else 1) * aIn)) := by
  let lam := c₁ / cΓ
  let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
  let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  let L := G ^ (m + 1) * (ENNReal.ofReal (2 * lam) + S)
  have hS : S < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (item5_covarianceBirth_allocationConstant_lt_top (m + 2))
  have hL : L < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hS⟩)
  refine ⟨L.toReal + 1, by positivity, ?_⟩
  intro D P Q J F tags κ κWide τ bWide δ q Cz Cs η aIn a hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall
    hP hQ hPQ hpTag hqTag X Y s T keep tag
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  let B (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) k z i :=
    initialEndpointChildCap k i (item5AllocationSlots owner i).length ρ
      (ENNReal.ofReal δ) (ENNReal.ofReal q) (ENNReal.ofReal Cend) (ENNReal.ofReal aIn) (keep z)
  let W (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) :=
    ENNReal.ofReal (item5InheritedAllocationFactor word (owner ∘ Fin.cast hw)) *
      ENNReal.ofReal (4 / (((r + 1 + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * lam ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1))
  let cap r owner (c : Fin (r + 2) → Item5InputComponent) k :=
    if c = (fun _ => .regular) then W r owner *
      (if tag then ∑ p, ∏ i, B r owner k (i == p) i else ∏ i, B r owner k false i) else 0
  have hb₀ := zero_le_one.trans hb
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hz : (X.history 0).2 = 0 := hP.1
  have hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    have hp : X.paired 0 = P.oldPair 0 := by
      change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
      rw [hP.1, add_zero, item5_rescalePairing_one]
    rw [hp]
    exact Item5PrescribedExpansion.KernelChart.item5ShellControl_initial_lowerRate
      (by positivity) hrate (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hOrd (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal δ := by
    rcases hZ with rfl | rfl
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hP.2.1
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hQ.2.1
  have hTag (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) (ht : none ∈ tags) :
      wickJoinedNormAt Z.ordinary κWide b s ≤ ENNReal.ofReal q := by
    rcases hZ with rfl | rfl
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hpTag.1 ht)
    · exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans (hqTag.1 ht)
  have hEnd (Z : Item5PrimitivePrefix D) (hZ : Z = X ∨ Z = Y) :
      item5EndpointMass (Item5Expansion.positiveWords Z.initial) κWide b s ρ ≤ ENNReal.ofReal Cend := by
    rcases hZ with rfl | rfl
    · exact (Item5PrescribedExpansion.sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hP.2.2.2.2.2.1
    · exact (Item5PrescribedExpansion.sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hQ.2.2.2.2.2.1
  have hDiff : wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s ≤ ENNReal.ofReal aIn := by
    have he : Y.ordinary.add (X.ordinary.smul (-1)) =
        (X.ordinary.add (Y.ordinary.smul (-1))).smul (-1) := by
      apply JetKernel.ext_value
      funext n l x
      simp only [JetKernel.add, JetKernel.smul, neg_one_mul, neg_add_rev, neg_neg]
    rw [he, wickJoinedNormAt_neg]
    exact (Item5PrescribedExpansion.joinedEndpoint_le_of_degree _ hb₀ hbb hs).trans hPQ.2.1
  have hDiffS : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
        κWide b s ρ ≤ ENNReal.ofReal aIn :=
    (Item5PrescribedExpansion.sourceEndpoint_le_of_degree _ hb₀ hbb hs).trans hPQ.2.2.1
  have henv := sourceWickBranch_env_of_groupedInherited X Q.toPrimitive 0 m none
    (fun _ h => by cases h) pivot F κ τ b (keep tag) cap (fun r owner c k =>
      initialEndpointFixedAllocation_env_of_endpointBounds X Y rfl rfl hz
        hP.2.2.2.2.1 hQ.2.2.2.2.1 word hw (pivot r) owner k c F tags
        hκ hτ (zero_lt_one.trans_le hb) hρ hwide h₁ hΓ hM hreserve hg
        hOrd hTag hEnd hDiff hDiffS tag)
  refine henv.of_le (fun _ _ => le_rfl) ?_
  have hsum : (∑' r, ∑' owner, ∑' c, ∑' k, cap r owner c k) =
      inheritedBranchSeries word hw lam tag B := by
    unfold inheritedBranchSeries
    apply tsum_congr
    intro r
    apply tsum_congr
    intro owner
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro k
    rw [tsum_eq_single (fun _ => .regular)]
    · exact ite_eq_left rfl
    · intro c hc
      exact ite_eq_right hc
  rw [hsum]
  refine (initialEndpointBranchSeries_le word hw lam (div_nonneg h₁ hΓ.le)
    hρ hδ hδ₁ hsmall tags tag).trans ?_
  rw [hw]
  change (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal aIn * L ≤ _
  have hq' : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  have he : (if tag then ENNReal.ofReal q else 1) = ENNReal.ofReal (if tag then q else 1) := by
    cases tag <;> simp
  have hC : 0 ≤ L.toReal + 1 := by positivity
  have hprod :
      ENNReal.ofReal ((L.toReal + 1) * (if tag then q else 1) * aIn) =
        ENNReal.ofReal (L.toReal + 1) * ENNReal.ofReal (if tag then q else 1) * ENNReal.ofReal aIn := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC hq'), ENNReal.ofReal_mul hC]
  change _ ≤ ENNReal.ofReal ((L.toReal + 1) * (if tag then q else 1) * aIn)
  rw [he, hprod]
  have hL' : L ≤ ENNReal.ofReal (L.toReal + 1) :=
    (ENNReal.ofReal_toReal hL.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  calc
    _ ≤ ENNReal.ofReal (if tag then q else 1) * ENNReal.ofReal aIn * ENNReal.ofReal (L.toReal + 1) :=
      mul_le_mul_right hL' _
    _ = _ := by ac_rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
