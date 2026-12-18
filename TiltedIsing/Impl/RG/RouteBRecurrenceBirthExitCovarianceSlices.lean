-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceEmpty
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCovarianceMarks
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitColourPrice
public import TiltedIsing.Impl.RG.RouteBVacuumCovarianceSourcedPrice

import TiltedIsing.Impl.RG.RouteBVacuumInheritedColor
import Mathlib.Tactic

/-! # Tested label slices for the scalar covariance birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- At a fixed Wick history the scalar covariance marks admit the same
relative envelopes for ordinary children and the same tested slices
for sourced children. The latter use the new chronological cursor. -/
theorem packet9_vacuumCovarianceBirth_testedMarkSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M δ θ : ℝ} (hb : 0 < b)
    (hκ : 0 ≤ κ + τ) (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl (j+1) (P.oldPair (j+1)) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl (j+1) (Q.oldPair (j+1)) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl (j+1) (P.toPrimitive.paired (j+1)) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl (j+1) (Q.toPrimitive.paired (j+1)) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q (j+1) κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history (j+1)).2 ≠ 0) (hζQ : 1 + (Q.history (j+1)).2 ≠ 0) :
    let J := j+1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let N := vacuumPairs d - h.1.val.toList.length
    let Mark := Fin h.1.val.toList.length ⊕ (Fin N × Fin N)
    let V (z : ∀ i, I i) (x : Space) (v : Mark) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr v⟩, z, x⟩
    let s := infraredScale D.shell J
    let H : Hist J := fun a => Y.history a.val
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i) (Y.addressRemainder J)
    let ordinary i := emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (owner 0) i (c i)
    let mass := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    let ζ := 1 + (Q.history J).2
    let ζmax := max 1 (max ‖1 + (P.history J).2‖ ‖ζ‖)
    let activity := ‖ζ‖ * δ + ‖(Q.history J).2 - (P.history J).2‖
    let a := Real.sqrt ((ζmax * cΓ) / ‖ζ‖) / b
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (owner 0) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let pin := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      ∑ v : Mark, Item5VacuumRootedLabel.parentMass X Y J d u (V z x v) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y J d u (V z x v) F κ τ i (keep i)) *
        ∏ q, ‖A q (pin.2.val q)‖ₑ) ≤
      ENNReal.ofReal (activity * (r + (vacuumPairs d - r) ^ 2 : ℕ)) *
        ENNReal.ofReal (((m + 1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
          (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r * ∏ i, a ^ (d.degree i + 2)) *
          ((cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0 := by
  intro J X Y I Space N Mark V s H U ordinary mass ζ ζmax activity a p hc hregular htaylor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hHY : Y.history J = Q.history J := ite_eq_left (Nat.lt_succ_self J)
  have hζ : 1 + KernelChart.z H = ζ := by change 1 + (Y.history J).2 = _; rw [hHY]
  have htree : h.1.val.toList.length = r := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hqr : r ≤ vacuumPairs d := by
    have hdeg : (∑ i, (d.degree i + 2)) = vacuumPairs d + vacuumPairs d := d.sum_degree_eq
    have hmin : (∑ _i : Fin (r+1), 2) ≤ ∑ i, (d.degree i + 2) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmin
    change (r + 1) * 2 ≤ _ at hmin
    rw [hdeg] at hmin
    omega
  let n i := (d.family.words i).length
  let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
    else sineBranchDegreeWeight b s (n i)
  let price i := ENNReal.ofReal (g i)
  let normFactor i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ
  let cap i := normFactor i * (price i)⁻¹ * ∑ l,
    if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  have hprice₀ i : price i ≠ 0 := by
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    unfold g
    split
    · positivity
    · unfold sineBranchDegreeWeight
      positivity
  have hempty i (hi : i ∉ Set.range owner) : item5AllocationSlots owner i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a _
    exact hi ⟨a.val, a.property⟩
  let L z := Item5VacuumRootedLabel.parentOrientations X J d owner z c
  let charge (z : ∀ i, I i) i := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
    s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
  have hOrd i (hi : i ∉ Set.range owner) :
      ∃ E : I i → ENNReal, (∀ u (z : ∀ t, I t) (x : Space) v, charge z i *
        Item5VacuumRootedLabel.childMass X Y J d u (V z x v) F κ τ i (keep i) ≤ E (z i)) ∧
        (∑' z, E z) ≤ cap i := by
    have hnil := hempty i hi
    have hsel : c i ∈ Item5CenteredState.selection D J [] := by
      let z (t : Fin (r + 1)) : I t := (⟨fun _ => ((0, JetMultiIndex.zero), 0), rfl⟩, fun _ => default)
      simpa only [hnil, List.map_nil] using hc z i
    obtain ⟨E, B, hsum, hB⟩ := packet9_vacuumCovarianceEmptyChild_labelSlices X Y j
      d owner i hnil c hsel F κ τ hb (mul_nonneg hM hs.le) (keep i)
      (by change 1 + (Y.history J).2 ≠ 0; rwa [hHY]) (hregular i hi) (htaylor i hi)
    refine ⟨fun z => (price i)⁻¹ * B z, ?_, ?_⟩
    · intro u z x v
      let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      let jet := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
      let move := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s))
      let child := Item5VacuumRootedLabel.childMass X Y J d u (V z x v) F κ τ i (keep i)
      have hsWord : S.word = [] := by
        unfold S item5RootedBranchChildRequest
        simp [hnil, Item5RemainderSlot.translateSources]
      have hW : Item5VacuumRootedLabel.childRequestWeight S b s = price i * jet := by
        unfold Item5VacuumRootedLabel.childRequestWeight
        rw [hsWord, show S.legs = Prod.fst ∘ (z i).1.val from rfl, List.length_nil, engineeringDimension]
        simp only [price, g, ite_eq_right hi, jet, sineBranchDegreeWeight, Nat.cast_zero, sub_zero]
        rw [← ENNReal.ofReal_mul (by positivity)]
        rw [show -(2 - (S.degree : ℝ) / 2) = (S.degree : ℝ) / 2 - 2 by ring]
        congr 1
        let t := s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)
        change b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2 - 2) * t =
          b ^ n i * s ^ ((n i : ℝ) / 2 - 2) / (n i).factorial * t
        rw [div_mul_eq_mul_div]
      have hmove : 0 ≤ (L z i).elim 1 (fun _ => M * s) := by cases L z i <;> simp <;> positivity
      have hp := (hB h u z x v).1
      change Item5VacuumRootedLabel.childRequestWeight S b s * child ≤ _ at hp
      rw [hW] at hp
      have hpaid := (mul_le_mul_right hp move).trans (hB h u z x v).2
      change ENNReal.ofReal _ * child ≤ _
      rw [ENNReal.ofReal_mul hmove]
      change (move * jet) * child ≤ _
      calc
        _ = (price i)⁻¹ * (move * ((price i * jet) * child)) := by
          rw [show move * ((price i * jet) * child) = price i * ((move * jet) * child) by ac_rfl,
            ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) ENNReal.ofReal_ne_top, one_mul]
        _ ≤ _ := mul_le_mul_right hpaid _
    · rw [ENNReal.tsum_mul_left]
      change _ ≤ _
      have hsum' : (∑' z, B z) ≤ normFactor i * ∑ l,
          if jetKernelOneStepWordColorMask (d.color i) l then ordinary i (d.degree i) l else 0 := by
        dsimp only [normFactor, ζ]
        rw [← hHY]
        exact hsum
      refine (mul_le_mul_right hsum' _).trans_eq ?_
      simp only [cap, mass, packet9AllocatedCoverLabelMass, ite_eq_right hi]
      ac_rfl
  choose E hE using hOrd
  let empty (i : Fin (r+1)) (z : I i) := if hi : i ∉ Set.range owner then E i hi z else 0
  let src i x z := (price i)⁻¹ * (normFactor i * packet9VacuumSourcedSlice d owner i (U i) κ b s x z)
  let B (i : Fin (r+1)) (x : Pt) (z : I i) := if i ∈ Set.range owner then src i x z else empty i z
  have hdom (u : Pt) (z : ∀ i, I i) (x : Space) (v : Mark) i :
      charge z i * Item5VacuumRootedLabel.childMass X Y J d u (V z x v) F κ τ i (keep i) ≤
        B i (item5BranchAbsolutePivot u z x i) (z i) := by
    by_cases hi : i ∈ Set.range owner
    · let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        obtain ⟨t, ht⟩ := hi
        have hmem := item5AllocationSlots_mem owner i ⟨t, ht⟩
        intro hn
        exact List.not_mem_nil (hn ▸ List.mem_map_of_mem hmem)
      have hsword : S.word ≠ [] := by
        change List.map _ ((item5AllocationSlots owner i).map (z i).2) ≠ []
        exact fun he => hword (List.map_eq_nil_iff.mp he)
      have hci : c i = .regular := by simpa [Item5CenteredState.selection, hword] using hc z i
      have hL : L z i = none := by
        unfold L Item5VacuumRootedLabel.parentOrientations
        rw [hci]
        rfl
      have hread := packet9_vacuumCovarianceSourcedChild_eq_pricedSlice X Y J
        d owner h c i v z x u F κ τ hb.le (keep i) hci hsword (by rwa [hζ])
      simp only [charge, B, ite_eq_left hi, src, hL, Option.elim_none, one_mul]
      let W := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        Item5VacuumRootedLabel.childMass X Y J d u (V z x v) F κ τ i (keep i)
      have hpay : price i * W = normFactor i * packet9VacuumSourcedSlice
          d owner i (U i) κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
        have hp : price i = ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
            s ^ ((S.degree : ℝ) / 2)) := by simp only [price, g, ite_eq_left hi]; rfl
        rw [hp, show normFactor i = ‖(1 + KernelChart.z H)⁻¹ ^ (n i / 2)‖ₑ by rw [hζ]]
        exact hread
      change W ≤ (price i)⁻¹ * _
      rw [← hpay, ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) ENNReal.ofReal_ne_top, one_mul]
    · simpa only [B, empty, ite_eq_right hi, dite_eq_left hi] using (hE i hi).1 u z x v
  have hfree i (hi : i ∉ Set.range owner) (x : Pt) (z : I i) :
      B i x z * (∏ p : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i p).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i p)))‖ₑ) ≤ empty i z := by
    have : IsEmpty (Fin (item5AllocationSlots owner i).length) :=
      ⟨fun a => by simpa [hempty i hi] using a.isLt⟩
    simp only [B, ite_eq_right hi, Finset.prod_of_isEmpty, mul_one, le_rfl]
  have hfreesum i (hi : i ∉ Set.range owner) : (∑' z, empty i z) ≤ cap i := by
    simpa only [empty, dite_eq_left hi] using (hE i hi).2
  have hpins i (hi : i ∈ Set.range owner) :
      (∑' (x : Pt) (z : I i), B i x z * (∏ p : Fin (item5AllocationSlots owner i).length,
        ‖A (item5AllocationSlotsEquiv owner i p).val
          (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i p)))‖ₑ)) ≤ cap i := by
    simp only [B, ite_eq_left hi, src, cap]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    rw [packet9_tsum_vacuumSourcedSlice d owner i (U i) A hb.le hs.le]
    have he : Even (d.degree i) := by
      obtain ⟨t, ht⟩ := d.even i
      exact ⟨t - 1, by omega⟩
    simp_rw [mass, packet9AllocatedCoverLabelMass, ite_eq_left hi, ite_eq_left he]
    rw [packet9_vacuumTestedCoverMask_sum_eq d i (U i)]
    exact le_of_eq (mul_left_comm _ _ _)
  have hMarks := packet9_vacuumCovarianceBirth_testedMarkSum_le_of_childMass P Q J d owner h c
    F keep A hκ hRate hWide hθ hθ' h₁.le hΓ.le hM hδ hP hQ hScaledP hScaledQ hPQ hζP hζQ
    B empty cap hc hdom hfree hfreesum hpins
  refine hMarks.trans ?_
  let marks := (r + (vacuumPairs d - r) ^ 2 : ℕ)
  let gram := (ζmax * (cΓ * s)) ^ (vacuumPairs d - r)
  let pins := ENNReal.ofReal
    (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
      (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
    ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)
  let normalizer := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ
  let labels := ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  let fees := ∏ i, normFactor i * (price i)⁻¹
  have hColour := packet9_vacuumCovarianceBirth_colorFactor_le d owner (θ := θ) ζ hb hs h₁ hΓ hζQ
    (show 1 ≤ ζmax by exact le_max_left _ _) hqr
  change normalizer * ENNReal.ofReal gram * pins * fees ≤ _ at hColour
  simp only [d.length] at hColour
  simp only [htree]
  change normalizer * ENNReal.ofReal ((marks : ℝ) * (activity * gram)) *
      ((∏ i, cap i) * pins) ≤ _
  have hAct : 0 ≤ activity := by unfold activity; positivity
  calc
    _ = ENNReal.ofReal (activity * marks) * (normalizer * ENNReal.ofReal gram * pins * fees) * labels := by
      rw [show (marks : ℝ) * (activity * gram) = activity * marks * gram by ring,
        ENNReal.ofReal_mul (mul_nonneg hAct (Nat.cast_nonneg _))]
      simp only [cap, Finset.prod_mul_distrib, labels, fees]
      ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hColour) le_rfl

end TiltedIsing.Impl.RG.Weak51
end
