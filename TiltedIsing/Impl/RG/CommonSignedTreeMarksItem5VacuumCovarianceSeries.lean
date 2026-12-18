-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchEstimate

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedOrdinaryBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceActivityCaps
import Mathlib.Tactic
import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # Positive-shell scalar covariance bounds over all allocations and arities -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- At a fresh positive-shell switch the complete line and cofactor part of the
weighted scalar cutoff costs one covariance variation and the allocated source
growth. The tag factor follows the child supplying it, including at zero. -/
theorem weightedVacuumCovariance_le_of_predecessorBounds :
    ∃ L : ℝ, 0 < L ∧ ∀ {D : KernelChart} {m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) (word : SourceWord) (hw : word.length = m + 1)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M changeCost U activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hX : D.item5ShellControl (j + 1) (X.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl (j + 1) (Y.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M changeCost)
    (hζX : 1 + (X.history (j + 1)).2 ≠ 0) (hζY : 1 + (Y.history (j + 1)).2 ≠ 0)
    (hd : 0 ≤ changeCost) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history (j + 1)).2‖ ≤ U) (hUY : ‖1 + (Y.history (j + 1)).2‖ ≤ U)
    (hact : ‖1 + (Y.history (j + 1)).2‖ * changeCost + ‖(Y.history (j + 1)).2 - (X.history (j + 1)).2‖ ≤ activity)
    {Cs g δ q B₀ K : ℝ} (hCs : 0 ≤ Cs) (hg : 0 ≤ g) (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (hB₀ : 0 ≤ B₀) (hb₁ : 1 ≤ b) (B : Bool → ℕ → ℝ)
    (hB : ∀ flag o, o ≤ m → 0 ≤ B flag o) (hK : 1 ≤ K)
    (hKB : ∀ flag o, o ≤ m → (Item5InputComponent.all.card : ℝ) *
      (B flag o + if flag then 0 else inheritedSingletonConstant b Cs) ≤ K),
    let J := j + 1
    let old := X.toPrimitive.replaceBefore Y.toPrimitive J
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (J + 1)
    let s := infraredScale D.shell J
    let t := infraredScale D.shell (J + 1)
    let ζ := 1 + (Y.history J).2
    let U₀ := max 1 ((Item5InputComponent.all.card : ℝ) *
      (B₀ + D.item5OrdinaryBranchLocalConstant b M))
    let lam := c₁ / cΓ
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let w flag := Item5AddressFamily.allSegmentsWeight D τ (keep flag)
    let pred flag o := ENNReal.ofReal ((if flag then q else 1) * g ^ (o + 1) * B flag o)
    let price := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ))
    let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
      ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 1) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
    let row (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (v : Item5VacuumRootedLabel d m) :=
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow old new J F κ τ tag tags (item5VacuumPinnedWord out.1)
        ⟨⟨r, d⟩, out.2⟩
    4 * (Real.sqrt ((U * cΓ) / ‖ζ‖) / b) ≤ 1 / 4 →
    ‖ζ‖ ≤ 2 → U₀ * δ ≤ 1 → lam * (U₀ * δ) ≤ 1 →
    (∀ e v w, ‖Y.source J e v w‖ ≤ Cs * g) →
    max ‖(Y.history J).1‖ ‖(Y.history J).2‖ ≤ 1 →
    (∀ flag, keep flag [some J] →
      max ‖(Y.history J).1‖ ‖(Y.history J).2‖ ≤ if flag then q else δ) →
    (∀ flag, Item5OrdinaryRow.mass (fun p => (new.addressRemainder J p.slot).cutoffMass F (w flag))
      κ b s s ≤ ENNReal.ofReal (B₀ * (if flag then q else δ))) →
    (∀ flag o, o ≤ m → Env (item5RelativeOccurrenceRow (new.addressRemainder J)
        (D.item5PositiveAddressTransport.remainder new J o) F (w flag) κ b s s) (pred flag o)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' r : ℕ, ∑' d : SourceRGVacuumColorDatum (r + 1),
        ∑ owner : Fin (m + 1) → Fin (r + 1), ∑ h : ChannelIx d.family,
        ∑' c : Fin (r + 1) → Item5InputComponent, ∑' z, ∑' x,
          ∑ k : Fin h.1.val.toList.length ⊕
            (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
              row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩) ≤
      (price * ENNReal.ofReal (L * activity)) *
        ((ENNReal.ofReal (K * g)) ^ (m + 1) * ((if tag then ENNReal.ofReal (U₀ * q) else 1) * S)) := by
  obtain ⟨L, hL, hcount⟩ := sum_weightedVacuumCovariance_allColors_le_of_predecessors
  refine ⟨L, hL, ?_⟩
  intro D m X Y j word hw F tags tag u κ τ b c₁ cΓ M changeCost U activity
    hκ hτ hb hX hY hXY hζX hζY hd h₁ hΓ hM hU hUX hUY hact
    Cs g δ q B₀ K hCs hg hδ hq hB₀ hb₁ B hB hK hKB
    J old new s t ζ U₀ lam keep w pred price S row hreserve hζ hsmall hsmall' hsrc hsmallLocal hlocal hOrd hPred
  let l (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1)) :=
    (item5AllocationSlots owner i).length
  let R := M * s
  let C := Cs * g
  let A r owner (c : Fin (r + 1) → Item5InputComponent) flag i :=
    covarianceChildLabelCap new j F κ τ b R C (keep flag) (owner 0) i (c i) (l r owner i)
      (pred flag (l r owner i - 1))
  let Bnd r owner flag i := ∑ c ∈ Item5InputComponent.all, A r owner (fun _ => c) flag i
  let coeff := price * ENNReal.ofReal (L * activity)
  let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  have hh : new.history J = Y.history J := ite_eq_left (Nat.lt_succ_self J)
  have hζnew : 1 + (new.history (j + 1)).2 = ζ := by
    have he : new.history (j + 1) = Y.history J := hh
    exact congrArg (fun h : JetFlowLocalVector × ℂ => 1 + h.2) he
  have hlength r owner i : l r owner i ≤ m + 1 := by
    exact (Finset.single_le_sum (f := l r owner) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (allocationLength_sum (m + 1) (r + 1) owner)
  have hne r owner i (hi : l r owner i = 0) : i ≠ owner 0 := by
    intro h
    subst i
    have hp : item5AllocationSlots owner (owner 0) = [] := List.length_eq_zero_iff.mp hi
    exact List.not_mem_nil (hp ▸ item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩)
  have hreg r owner flag i (hi : l r owner i = 0) :
      Item5OrdinaryRow.mass (new.inheritedOrdinaryRegularRows new J F τ (keep flag) (owner 0) i) κ b s s ≤
        ENNReal.ofReal (B₀ * (if flag then q else δ)) := by
    have he : new.inheritedOrdinaryRegularRows new J F τ (keep flag) (owner 0) i =
        fun p => (new.addressRemainder J p.slot).cutoffMass F (w flag) := by
      funext p
      unfold Item5PrimitivePrefix.inheritedOrdinaryRegularRows
      rw [ite_eq_right (hne r owner i hi), ite_self]
    rw [he]
    exact hOrd flag
  have hT r owner flag i (hi : l r owner i = 0) (hD : D.loc = .taylor) :
      Item5OrdinaryRow.mass (fun v => new.inheritedTaylorChild new J F τ (keep flag) (owner 0) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤ := by
    rw [new.inheritedTaylorChild_mass new J F κ b τ (keep flag) (owner 0) i]
    refine ENNReal.add_lt_top.mpr ⟨(hreg r owner flag i hi).trans_lt ENNReal.ofReal_lt_top, ?_⟩
    split
    · let H : Hist J := fun t => (if i < owner 0 then new else new).history t.val
      have hζH : ‖1 + KernelChart.z H‖ ≤ 2 := by
        change ‖1 + ((if i < owner 0 then new else new).history J).2‖ ≤ 2
        rw [ite_self, hh]
        exact hζ
      exact (D.item5TaylorOldLocal_joined_le hD H κ b hζH).trans_lt ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  let localCost (flag : Bool) := if flag then q else δ
  let cap (flag : Bool) (n : ℕ) := if n = 0 then ENNReal.ofReal (B₀ * localCost flag) +
      (if keep flag [some J] then ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * localCost flag) else 0)
      else pred flag (n - 1) + ‖ζ‖ₑ *
        (if n = 1 ∧ keep flag [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0)
  have hcap (r : ℕ) (owner : Fin (m + 1) → Fin (r + 1)) c flag i :
      A r owner c flag i ≤ cap flag (l r owner i) := by
    by_cases hi : l r owner i = 0
    · have hg' := inheritedChildLabelCap_le_allocatedBudget new new j F κ τ b R C hb (keep flag)
        (owner 0) i (l r owner i) (pred flag (l r owner i - 1)) (c i)
        (fun h => (hreg r owner flag i h).trans_lt ENNReal.ofReal_lt_top) (hT r owner flag i)
      simp only [A, covarianceChildLabelCap, hi, ite_true, inheritedAllocatedChildBudget] at hg' ⊢
      have ho := inheritedEmptyChildBudget_le_of_history new new j F κ τ b M hb₁ hM rfl (keep flag)
        (owner 0) i (localCost flag) (by rw [hh]; exact hζ) (by rw [hh]; exact hsmallLocal)
        (fun h => by rw [hh]; exact hlocal flag h.2) _ (hreg r owner flag i hi)
      have htag : (i ≠ owner 0 ∧ keep flag [some (j + 1)]) ↔ keep flag [some J] :=
        and_iff_right (hne r owner i hi)
      simpa only [cap, hi, ite_true, htag, localCost] using hg'.trans ho
    · unfold A covarianceChildLabelCap cap
      rw [ite_eq_right hi, ite_eq_right hi]
      rw [hζnew]
      split <;> simp
  have hcapFin flag n : cap flag n < ⊤ := by
    unfold cap
    split
    · exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, by split <;> simp⟩
    · refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top enorm_lt_top ?_⟩
      split
      · exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
          (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      · exact ENNReal.zero_lt_top
  have hnum := covarianceActivityCaps_of_bounds new j m F tags (κ := κ) (τ := τ) (b := b) (M := M)
    B hCs hg hδ hq hB₀ hB hK hKB (by rw [hh]; exact hζ) hsmall
  let G := ENNReal.ofReal (K * g)
  let q₀ := ENNReal.ofReal (U₀ * q)
  have hBnd r owner flag i : Bnd r owner flag i ≤
      (if flag then q₀ else if l r owner i = 0 then ENNReal.ofReal (U₀ * δ) else 1) * G ^ l r owner i := by
    have hl := hlength r owner i
    have hsum : Bnd r owner flag i ≤ (Item5InputComponent.all.card : ENNReal) * cap flag (l r owner i) := by
      unfold Bnd
      refine (Finset.sum_le_sum fun c _ => hcap r owner (fun _ => c) flag i).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine hsum.trans ?_
    cases flag
    · simpa only [cap, hζnew, keep, Bool.false_and, Bool.false_eq_true, ite_false, localCost, pred, C, G] using hnum false false (l r owner i) hl
    · simpa only [cap, hζnew, keep, Bool.true_and, Bool.and_true, ite_true, localCost, pred, C, G, q₀] using
        hnum true true (l r owner i) hl
  let W r owner := ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l r owner i).factorial : ℝ)) *
    ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
  let block r owner (c : Fin (r + 1) → Item5InputComponent) (d : SourceRGVacuumColorDatum (r + 1)) :=
    ∑ h : ChannelIx d.family,
      ∑' z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i,
      ∑' x : {x : Fin (r + 1) → Pt // x (owner 0) = 0},
        ∑ k : Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)),
            row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
  let Prod r owner (c : Fin (r + 1) → Item5InputComponent) :=
    if tag then ∑ p, ∏ i, A r owner c (i == p) i else ∏ i, A r owner c false i
  have hblock r owner c : scale * (∑' d, block r owner c d) ≤ coeff * W r owner * Prod r owner c := by
    have h := hcount X Y j word hw owner c F tags tag u hκ hτ hb hX hY hXY hζX hζY hd h₁ hΓ hM hU hUX hUY
      hact C (fun flag i => pred flag (l r owner i - 1)) hreserve hsrc
      (fun flag i => (hcap r owner c flag i).trans_lt (hcapFin flag (l r owner i)))
      (fun flag i hi => (hreg r owner flag i hi).trans_lt ENNReal.ofReal_lt_top)
      (hT r owner)
      (fun flag i o ho => by
        have hn := hlength r owner i
        have hel : l r owner i = o + 1 := ho
        rw [hel] at hn
        have ho' : o ≤ m := Nat.le_of_succ_le_succ hn
        simpa only [hel, Nat.add_sub_cancel] using hPred flag o ho')
    refine h.trans_eq ?_
    have hLact : 0 ≤ L * activity := mul_nonneg hL.le
      ((add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact)
    let f := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ)
    let a := ((m + 1).factorial : ℝ)⁻¹
    let p := ∏ i, ((l r owner i).factorial : ℝ)
    let w := lam ^ r * (1 / 2 : ℝ) ^ r
    change ENNReal.ofReal (f * a * p) * ENNReal.ofReal (L * activity * w) * Prod r owner c = _
    rw [mul_assoc f a p, ENNReal.ofReal_mul (by unfold f; positivity : 0 ≤ f),
      ENNReal.ofReal_mul hLact]
    unfold W coeff price
    change ENNReal.ofReal f * ENNReal.ofReal (a * p) *
      (ENNReal.ofReal (L * activity) * ENNReal.ofReal w) * Prod r owner c =
        ENNReal.ofReal f * ENNReal.ofReal (L * activity) *
          (ENNReal.ofReal (a * p) * ENNReal.ofReal w) * Prod r owner c
    ac_rfl
  have hProd r owner (f : Fin (r + 1) → Bool) :
      (∑' c : Fin (r + 1) → Item5InputComponent, ∏ i, A r owner c (f i) i) =
        ∏ i, Bnd r owner (f i) i := by
    let a (flag : Bool) (i : Fin (r + 1)) (c : Item5InputComponent) := A r owner (fun _ => c) flag i
    exact inheritedChildLabelCap_tsum_componentProduct a f
  have hProd' r owner : (∑' c, Prod r owner c) =
      if tag then ∑ p, ∏ i, Bnd r owner (i == p) i else ∏ i, Bnd r owner false i := by
    cases tag
    · exact hProd r owner (fun _ => false)
    · change (∑' c, ∑ p, ∏ i, A r owner c (i == p) i) = _
      rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      exact Finset.sum_congr rfl fun p _ => hProd r owner (fun i => i == p)
  let E r := Equiv.arrowCongr (finCongr hw) (Equiv.refl (Fin (r + 1)))
  have hlen r (o : Fin word.length → Fin (r + 1)) i :
      l r (E r o) i = (subword word o i).length := by
    let T : {a : Fin word.length // o a = i} ≃ {a : Fin (m + 1) // E r o a = i} :=
      (finCongr hw).subtypeEquivOfSubtype (p := fun a => E r o a = i)
    simpa only [l, Fintype.card_fin] using Fintype.card_congr
      (((item5AllocationSlotsEquiv (E r o) i).trans T.symm).trans (item5SubwordSlotEquiv word o i).symm)
  have hseries := covarianceVacuumSeries_le_of_childActivities word (div_nonneg h₁ hΓ.le)
    (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) hδ) hsmall hsmall' G q₀ tag
    (fun r o => Bnd r (E r o)) (fun r o flag i => by simpa only [hlen] using hBnd r (E r o) flag i)
  have hsum r d owner : (∑ h : ChannelIx d.family, ∑' c, ∑' z, ∑' x,
      ∑ k, row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩) = ∑' c, block r owner c d := by
    exact (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
  let P r owner := if tag then ∑ p, ∏ i, Bnd r owner (i == p) i else ∏ i, Bnd r owner false i
  have hsum_le :
      scale * (∑' r, ∑' d, ∑ owner, ∑ h : ChannelIx d.family,
        ∑' c, ∑' z, ∑' x, ∑ k, row r d ⟨owner, ⟨h, c, .inr k⟩, z, x⟩) ≤
        coeff * ∑' r, ∑ owner, W r owner * P r owner := by
    simp_rw [hsum]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left (a := coeff)]
    apply ENNReal.tsum_le_tsum
    intro r
    simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro owner _
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun c => hblock r owner c).trans_eq ?_
    rw [ENNReal.tsum_mul_left, hProd', mul_assoc]
  refine hsum_le.trans (mul_le_mul_right ?_ coeff)
  have hreindex :
      (∑' r, ∑ owner, W r owner * P r owner) =
        ∑' r : ℕ, ∑ owner : Fin word.length → Fin (r + 1),
          ENNReal.ofReal ((word.length.factorial : ℝ)⁻¹ * ∏ i, ((subword word owner i).length.factorial : ℝ)) *
            ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * P r (E r owner) := by
    apply tsum_congr
    intro r
    refine Fintype.sum_equiv (E r).symm _ _ ?_
    intro owner
    rw [Equiv.apply_symm_apply]
    have hprod : (∏ i, ((l r owner i).factorial : ℝ)) =
        ∏ i, ((subword word ((E r).symm owner) i).length.factorial : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← hlen, Equiv.apply_symm_apply]
    unfold W
    rw [hprod, congrArg (fun n : ℕ => (n.factorial : ℝ)) hw]
  rw [hreindex]
  simpa only [hw, P, S, G, q₀] using hseries

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
