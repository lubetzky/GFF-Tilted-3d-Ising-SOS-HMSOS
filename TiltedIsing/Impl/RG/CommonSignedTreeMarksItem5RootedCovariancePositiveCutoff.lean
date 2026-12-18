-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceCountedCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorPredecessors

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedActivities

/-! # The positive-shell covariance cutoff bound from predecessor masses -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- On a positive shell the original covariance births obey the counted
bound from ordinary and positive predecessor masses. The remaining
activity inequality concerns only the two explicit scalar predecessor
budgets and the primitive local coefficients. -/
theorem sourceWickCovariance_positive_env_of_predecessorBounds
    {b cΓ : ℝ} (hb : 1 ≤ b) (hΓ : 0 < cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {D : KernelChart} (X Y : Item5PrescribedExpansion D) (j m : ℕ)
      (e : SourceWord) (he : e.length = m + 1)
      (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
        Fin (d.family.words i).length)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ τ c₁ M δ relativeChange activity C : ℝ}
      (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
      (htX : D.item5ShellControl (j + 1) (X.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htY : D.item5ShellControl (j + 1) (Y.oldPair (j + 1)) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
      (htXY : X.RelativePairing Y (j + 1) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M relativeChange)
      (hζX : 1 + (X.history (j + 1)).2 ≠ 0) (hζY : 1 + (Y.history (j + 1)).2 ≠ 0)
      (hd : 0 ≤ relativeChange) (h₁ : 0 ≤ c₁) (hM : 0 ≤ M)
      (hUX : ‖1 + (X.history (j + 1)).2‖ ≤ 97 / 96) (hUY : ‖1 + (Y.history (j + 1)).2‖ ≤ 97 / 96)
      (hact : ‖1 + (Y.history (j + 1)).2‖ * relativeChange +
        ‖(Y.history (j + 1)).2 - (X.history (j + 1)).2‖ ≤ activity)
      (hLζ : 95 / 96 ≤ ‖1 + (Y.history (j + 1)).2‖)
      (hC : ∀ e v w, ‖Y.source (j + 1) e v w‖ ≤ C)
      (hsmall : max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ 1)
      (localActivity : Bool → ℝ)
      (hlocal : ∀ a, (a = true → some (j + 1) ∈ tags) →
        max ‖(Y.history (j + 1)).1‖ ‖(Y.history (j + 1)).2‖ ≤ localActivity a)
      (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmallδ : c₁ / cΓ * δ ≤ 1)
      (G Q : ENNReal) (hG : G < ⊤) (hQ : Q < ⊤)
      (ord : Bool → ENNReal) (hord : ∀ a, ord a < ⊤) (pred : Bool → ℕ → ENNReal) (tag : Bool),
      let t := j + 1
      let s := infraredScale D.shell t
      let old := X.toPrimitive.replaceBefore Y.toPrimitive t
      let new := X.toPrimitive.replaceBefore Y.toPrimitive (t + 1)
      let keep (a : Bool) (ts : List (Option ℕ)) := a = true → ∃ k ∈ ts, k ∈ tags
      let w (a : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep a)
      let P := new.addressRemainder t
      let T := D.item5PositiveAddressTransport.remainder new t
      let cap a (l : ℕ) := if l = 0 then ord a +
        (if keep a [some t] then ENNReal.ofReal (D.item5OrdinaryBranchLocalConstant b M * localActivity a) else 0)
        else pred a (l - 1) + ‖1 + (Y.history t).2‖ₑ * (if l = 1 ∧ keep a [] then
          (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0)
      (∀ a, Item5OrdinaryRow.mass (fun p => (P p.slot).cutoffMass F (w a)) κ b s s ≤ ord a) →
      (∀ a o, o ≤ m → Env (item5RelativeOccurrenceRow P (T o) F (w a) κ b s s) (pred a o)) →
      (∀ (provider : Bool) (l : ℕ), l ≤ m + 1 →
        (Item5InputComponent.all.card : ENNReal) * cap (tag && provider) l ≤
          (if provider then Q else if l = 0 then ENNReal.ofReal δ else 1) * G ^ l) →
      let A := old.sourceWickAddresses new t false
      let covariance (v : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
        old.sourceWickMarkKind new t false (v.1.atAnchor 0) v.2 ≠ .child
      Env (fun u v => if covariance v then item5RelativeOccurrenceRow A
        (D.item5PositiveAddressTransport.wick old new t false m) F (w tag) κ b s
        (infraredScale D.shell (t + 1)) u v else 0)
        (Q * ENNReal.ofReal activity * (G ^ e.length *
          (ENNReal.ofReal (C₀ * (max 1 (c₁ / cΓ)) ^ e.length) *
            ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (e.length + 1) * (1 / 2 : ℝ) ^ r)))) := by
  obtain ⟨C₀, hC₀, hcount⟩ := sourceWickCovariance_env_of_countedColorSlices
    (zero_lt_one.trans_le hb) hΓ hdegree
  refine ⟨C₀, hC₀, ?_⟩
  intro D X Y j m e he pivot F tags κ τ c₁ M δ relativeChange activity C hκ hτ htX htY htXY
    hζX hζY hd h₁ hM hUX hUY hact hLζ hC hsmall localActivity hlocal hδ hδ₁ hsmallδ
    G Q hG hQ ord hord pred tag t s old new keep w P T cap hOrd hPred hCap A covariance
  let l {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) i := (item5AllocationSlots owner i).length
  have hlen {r : ℕ} (owner : Fin (m + 1) → Fin (r + 2)) i : l owner i ≤ m + 1 := by
    rw [← allocationLength_sum _ _ owner]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlabels (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2))
      (c : Fin (r + 2) → Item5InputComponent) := covarianceColor_env_of_predecessorBounds X Y j e he owner c F tags
    hκ hτ hb htX htY htXY hζX hζY hd h₁ hΓ hM hUX hUY hact
    (by norm_num) hLζ hC hsmall localActivity hlocal ord hord
    (fun a i => pred a (l owner i - 1)) hOrd
    (fun a i o hi => by
      have hl := hlen owner i
      rw [show l owner i = o + 1 from hi] at hl ⊢
      exact hPred a o (Nat.le_of_succ_le_succ hl))
  choose B hB hrows using hlabels
  let B' (r : ℕ) (owner : Fin (m + 1) → Fin (r + 2)) (p : Fin (r + 2))
      (c : Fin (r + 2) → Item5InputComponent) (i : Fin (r + 2)) := B r owner c (tag && (i == p)) i
  refine hcount old new t m e he pivot F κ τ c₁ δ G Q (ENNReal.ofReal activity)
    (keep tag) h₁ hδ hδ₁ hsmallδ hG hQ B' ?_ ?_
  · intro r owner p c i
    have hsum := hB r owner c (tag && (i == p)) i
    have hword : (subword e (owner ∘ Fin.cast he) i).length = l owner i := by
      rw [item5_subword_eq_allocationSlots, List.length_map]
      let E : {t : Fin e.length // (owner ∘ Fin.cast he) t = i} ≃
          {t : Fin (m + 1) // owner t = i} :=
        (finCongr he).subtypeEquivOfSubtype (p := fun t => owner t = i)
      simpa only [Fintype.card_fin] using Fintype.card_congr
        (((item5AllocationSlotsEquiv (owner ∘ Fin.cast he) i).trans E).trans
          (item5AllocationSlotsEquiv owner i).symm)
    refine (mul_le_mul_right hsum (Item5InputComponent.all.card : ENNReal)).trans ?_
    simp only [hword]
    by_cases hi : i = p
    · subst i
      simpa only [beq_self_eq_true, Bool.and_true, ite_true] using
        hCap true (l owner p) (hlen owner p)
    · have hc := hCap false (l owner i) (hlen owner i)
      simp only [beq_eq_false_iff_ne.mpr hi, Bool.and_false, Bool.false_eq_true, ite_false, hi,
        cap, keep, false_implies, and_true, ite_true] at hc ⊢
      exact hc
  · intro r owner c W
    obtain ⟨h₀, h₁⟩ := hrows r owner c W (pivot r W)
    cases tag
    · let value := ((if r + 1 ≤ W.pairs then ENNReal.ofReal activity *
        (ENNReal.ofReal (((2 : ℝ) ^ e.length)⁻¹ *
          ((e.length.factorial : ℝ)⁻¹ *
            ∏ i, ((subword e (owner ∘ Fin.cast he) i).length.factorial : ℝ))) *
          ENNReal.ofReal (((r + 1 + (W.pairs - (r + 1)) ^ 2 : ℕ) : ℝ) * sineBranchWeight W
            (1 / Real.sqrt (2 * (95 / 96 : ℝ)))
            (Real.sqrt ((97 / 96 : ℝ) / (95 / 96)) * (Real.sqrt cΓ / b)) (c₁ / cΓ))) else 0) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (W.color i) l then B r owner c false i (W.degree i) l else 0)
      refine h₀.of_le (fun _ _ => le_rfl) ?_
      change value ≤ _
      have hsingle : value ≤ ∑ _ : Fin (r + 2), value :=
        Finset.single_le_sum (f := fun _ : Fin (r + 2) => value) (fun _ _ => zero_le)
          (Finset.mem_univ (0 : Fin (r + 2)))
      refine hsingle.trans_eq ?_
      apply Finset.sum_congr rfl
      intro p _
      simp only [value, B', Bool.false_and]
      by_cases hp : r + 1 ≤ W.pairs <;> simp only [hp, ite_true, ite_false, zero_mul]
      ac_rfl
    · refine h₁.of_le (fun _ _ => le_rfl) ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      simp only [B', Bool.true_and]
      by_cases hp : r + 1 ≤ W.pairs <;> simp only [hp, ite_true, ite_false, zero_mul]
      all_goals exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
