-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildEmpty
public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitChildPrice
public import TiltedIsing.Impl.RG.RouteBVacuumInheritedSum
public import TiltedIsing.Impl.RG.RouteBVacuumTestedNormalization
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSourcedLocal
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSelectedCover

import TiltedIsing.Impl.RG.RouteBVacuumInheritedColor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingSlices
import Mathlib.Tactic

/-! # Tested label slices of the scalar child birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- A marked scalar child uses the normalized prepared and divisor
difference on its ordered subword. Its untouched siblings retain the
cursor readout and every ordinary child retains its relative envelope. -/
theorem packet9_vacuumChildBirth_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin (m+1) → Fin (r+1))
    (h : ChannelIx d.family) (c : Fin (r+1) → Item5InputComponent) (k : Fin (r+1))
    (F : Item5Cutoff) (A : Fin (m+1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) :
    let J := j+1
    let X := P.replaceBefore Q J
    let Y := P.replaceBefore Q (J+1)
    let Z i := if i < k then Y else X
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r+1) → Pt // x (owner 0) = 0}
    let V (z : ∀ i, I i) (x : Space) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let s := infraredScale D.shell J
    let H (T : Item5PrimitivePrefix D) : Hist J := fun a => T.history a.val
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    let U i := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) (H (Z i)) ((Z i).source J) F τ (fun _ => True) ((Z i).addressRemainder J)
    let ordinary i := if i = k then emptyBirthSelectedLabelMass X (H X) (H Y) F κ τ b (M*s) (fun _ => True) (c i)
      else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M*s) (fun _ => True) k i (c i)
    let mass := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    let a := (17 / 16 : ℝ) * (Real.sqrt (cΓ / ‖ζ‖) / b)
    let p := (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    D.item5ShellControl J (X.paired J) κWide c₁ cΓ M →
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, i = k → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => (Z i).inheritedTaylorChild (Z i) J F τ (fun _ => True) k i (v.1+1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let pin := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      Item5VacuumRootedLabel.parentMass X Y J d u (V z x) (κ+τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y J d u (V z x) F κ τ i (fun _ => True)) *
        ∏ q, ‖A q (pin.2.val q)‖ₑ) ≤
      ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ * (∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        (((r+1).factorial : ℝ)⁻¹ * (c₁ / cΓ)^r * ∏ i, a ^ (d.degree i + 2)) *
        ((cΓ / c₁)^((1-θ)*(p : ℝ)) * s ^ (-(2*θ*(p : ℝ))))) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0 := by
  intro J X Y Z I Space V s H ζ ξ U ordinary mass a p hScaled hζ hξ hmax hc hMarked hregular htaylor
  let keep (_ : Fin (r+1)) (_ : List (Option ℕ)) := True
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hζ₀ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
  have hside (i : Fin (r+1)) : (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z (H (Z i))‖ := by
    by_cases hi : i < k
    · simpa only [Z, ite_eq_left hi, ξ] using hξ
    · simpa only [Z, ite_eq_right hi, ζ] using hζ
  have hside₀ (i : Fin (r+1)) : 1 + KernelChart.z (H (Z i)) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le (hside i))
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
  let allowance (i : Fin (r+1)) := ENNReal.ofReal ((17 / 16 : ℝ) ^ n i)
  let normFactor i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ * allowance i
  let sourceNorm i := if i = k then 1 else ‖(1 + KernelChart.z (H (Z i)))⁻¹ ^ (n i / 2)‖ₑ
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
      ∃ E : I i → ENNReal, (∀ u (z : ∀ t, I t) (x : Space), charge z i *
        Item5VacuumRootedLabel.childMass X Y J d u (V z x) F κ τ i (keep i) ≤ E (z i)) ∧
        (∑' z, E z) ≤ cap i := by
    have hnil := hempty i hi
    have hsel : c i ∈ Item5CenteredState.selection D J [] := by
      let z (t : Fin (r + 1)) : I t := (⟨fun _ => ((0, JetMultiIndex.zero), 0), rfl⟩, fun _ => default)
      simpa only [hnil, List.map_nil] using hc z i
    obtain ⟨E, B, hsum, hB⟩ := packet9_vacuumChildBirthEmpty_labelSlices P Q j
      d owner c i k hnil hsel F κ τ hb (mul_nonneg hM hs.le) (keep i)
      hζ hξ hmax (hMarked i hi) (hregular i hi) (htaylor i hi)
    refine ⟨fun z => (price i)⁻¹ * B z, ?_, ?_⟩
    · intro u z x
      let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      let jet := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
      let move := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s))
      let child := Item5VacuumRootedLabel.childMass X Y J d u (V z x) F κ τ i (keep i)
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
      have hp := (hB h u z x).1
      change Item5VacuumRootedLabel.childRequestWeight S b s * child ≤ _ at hp
      rw [hW] at hp
      have hpaid := (mul_le_mul_right hp move).trans (hB h u z x).2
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
        simpa only [normFactor, allowance, mul_assoc] using hsum
      refine (mul_le_mul_right hsum' _).trans_eq ?_
      simp only [cap, mass, packet9AllocatedCoverLabelMass, ite_eq_right hi]
      ac_rfl
  choose E hE using hOrd
  let empty (i : Fin (r+1)) (z : I i) := if hi : i ∉ Set.range owner then E i hi z else 0
  let actual i := if i = k then packet9SourcedBirthCutoffInput X Y J F τ (keep i) else U i
  let src i x z := (price i)⁻¹ * (sourceNorm i * packet9VacuumSourcedSlice d owner i (actual i) κ b s x z)
  let B (i : Fin (r+1)) (x : Pt) (z : I i) := if i ∈ Set.range owner then src i x z else empty i z
  have hdom (u : Pt) (z : ∀ i, I i) (x : Space) i :
      charge z i * Item5VacuumRootedLabel.childMass X Y J d u (V z x) F κ τ i (keep i) ≤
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
      simp only [charge, B, ite_eq_left hi, src, hL, Option.elim_none, one_mul]
      let W := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        Item5VacuumRootedLabel.childMass X Y J d u (V z x) F κ τ i (keep i)
      have hpay : price i * W = sourceNorm i * packet9VacuumSourcedSlice
          d owner i (actual i) κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
        have hp : price i = ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
            s ^ ((S.degree : ℝ) / 2)) := by simp only [price, g, ite_eq_left hi]; rfl
        rw [hp]
        have hLeg : Prod.fst ∘ (z i).1.val = S.legs := rfl
        have hN : n i = S.degree := rfl
        by_cases hik : i = k
        · subst i
          simp only [sourceNorm, actual, ite_eq_left rfl, one_mul, W, V, hLeg]
          exact packet9_vacuumBirthSourcedChild_eq_pricedSlice P Q J d owner h c k z x u
            F κ τ hb.le (keep k) hci hsword
        · simp only [sourceNorm, actual, U, ite_eq_right hik, hN, W, V, hLeg]
          exact packet9_vacuumBirthSibling_eq_pricedSlice X Y J d owner h c k i hik z x u F κ τ hb.le
            (keep i) hci hsword (hside₀ i)
      change W ≤ (price i)⁻¹ * _
      rw [← hpay, ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) ENNReal.ofReal_ne_top, one_mul]
    · simpa only [B, empty, ite_eq_right hi, dite_eq_left hi] using (hE i hi).1 u z x
  have hfree i (hi : i ∉ Set.range owner) (x : Pt) (z : I i) :
      B i x z * (∏ t : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i t).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i t)))‖ₑ) ≤ empty i z := by
    have : IsEmpty (Fin (item5AllocationSlots owner i).length) :=
      ⟨fun t => by simpa [hempty i hi] using t.isLt⟩
    simp only [B, ite_eq_right hi, Finset.prod_of_isEmpty, mul_one, le_rfl]
  have hfreesum i (hi : i ∉ Set.range owner) : (∑' z, empty i z) ≤ cap i := by
    simpa only [empty, dite_eq_left hi] using (hE i hi).2
  have hpins i (hi : i ∈ Set.range owner) :
      (∑' (x : Pt) (z : I i), B i x z * (∏ t : Fin (item5AllocationSlots owner i).length,
        ‖A (item5AllocationSlotsEquiv owner i t).val
          (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i t)))‖ₑ)) ≤ cap i := by
    let test t := A (item5AllocationSlotsEquiv owner i t).val
    have hlabel (l : Fin (n i) → JetLeg) :
        sourceNorm i * packet9TestedCoverLabelMass (actual i) test κ b s l ≤
          normFactor i * packet9TestedCoverLabelMass (U i) test κ b s l := by
      by_cases hik : i = k
      · subst i
        simp only [sourceNorm, actual, U, ite_eq_left rfl, one_mul]
        have hnormalized (q : ℕ) (hq : 0 < q) (test₀ : Fin q → CoefficientRgEdge → ℂ) :
            packet9TestedCoverLabelMass (packet9SourcedBirthCutoffInput X Y J F τ (keep k)) test₀ κ b s l ≤
              normFactor k * packet9TestedCoverLabelMass (packet9FreshSelectedCover X Y J F τ) test₀ κ b s l := by
          cases q with
          | zero => omega
          | succ q =>
            have ha := packet9_freshSourcedLabelMass_le_normalized X Y J q (n k) F τ test₀ l (κ := κ)
              hb.le hs.le hζ hξ hmax
            rw [packet9_freshSelectedCover_testedLabelMass X Y J (q+1) (n k) F τ test₀ l hb.le hs.le]
            exact ha
        have hnonempty : 0 < (item5AllocationSlots owner k).length := by
          obtain ⟨t, ht⟩ := hi
          exact List.length_pos_of_mem (item5AllocationSlots_mem owner k ⟨t, ht⟩)
        exact hnormalized _ hnonempty test
      · simp only [sourceNorm, actual, ite_eq_right hik]
        exact mul_le_mul' (item5_birthSiblingNormalizer_enorm_le (hside i) hζ₀ hmax _) le_rfl
    have he : Even (d.degree i) := by
      obtain ⟨t, ht⟩ := d.even i
      exact ⟨t - 1, by omega⟩
    simp only [B, ite_eq_left hi, src, cap]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    rw [packet9_tsum_vacuumSourcedSlice d owner i (actual i) A hb.le hs.le]
    rw [Finset.mul_sum (s := Finset.univ)]
    have hslice :
        (∑ l, sourceNorm i * (if d.mask i l then packet9TestedCoverLabelMass (actual i) test κ b s l else 0)) ≤
          normFactor i * ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i) test κ b s l else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : d.mask i l
      · simpa only [ite_eq_left hl] using hlabel l
      · simp only [ite_eq_right hl, mul_zero, le_rfl]
    refine (mul_le_mul_right hslice _).trans_eq ?_
    simp_rw [mass, packet9AllocatedCoverLabelMass, ite_eq_left hi, ite_eq_left he]
    rw [packet9_vacuumTestedCoverMask_sum_eq d i (U i)]
    ac_rfl
  have hRows := packet9_vacuumInherited_testedSum_le_of_childMass X Y J d owner h c k
    F keep A hκ hRate hWide hθ hθ' h₁.le hΓ.le hM hScaled B empty cap hc hdom hfree hfreesum hpins
  refine hRows.trans_eq ?_
  let pins := ENNReal.ofReal
    (∏ _v : {v : {v : Fin (r+1) // v ≠ owner 0} // v.val ∈ Set.range owner},
      (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
    ENNReal.ofReal (∏ _v : {v : {v : Fin (r+1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)
  let parent := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ * ENNReal.ofReal ((cΓ*s)^(vacuumPairs d-r))
  let labels := ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then mass i (d.degree i) l else 0
  let fees := ∏ i, ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (price i)⁻¹
  have hColour := packet9_vacuumTested_colorFactor d owner (θ := θ) ζ hb hs h₁ hΓ hζ₀ hqr
  change parent * pins * fees = _ at hColour
  simp only [htree]
  change parent * ((∏ i, cap i) * pins) = _
  calc
    _ = (parent * pins * fees) * ((∏ i, allowance i) * labels) := by
      simp only [cap, normFactor, Finset.prod_mul_distrib, fees, labels]
      ac_rfl
    _ = _ := by
      rw [hColour, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      congr 1
      simp only [a, n, d.length, mul_pow, Finset.prod_mul_distrib]
      ring

end TiltedIsing.Impl.RG.Weak51
end
