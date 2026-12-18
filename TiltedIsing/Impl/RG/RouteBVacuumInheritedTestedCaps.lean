-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumSourcedPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEmptyColorSlices

import Mathlib.Tactic

/-! # Tested child caps for the inherited scalar channel -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- A fixed inherited scalar history with the actual child caps. The
sourced child is integrated against its allocated profiles. The empty
child uses its translation-independent ordinary slice, including the
sine displacement price. -/
theorem packet9_vacuumInherited_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hH : Y.history (j + 1) = X.history (j + 1)) (hΓ' : Y.source (j + 1) = X.source (j + 1))
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M) :
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let U i := if i = k then
      packet9RemainderCutoffKernel D F τ (keep i) (X.addressRemainderChange Y J)
      else packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i)
        (if i < k then Y.addressRemainder J else X.addressRemainder J)
    let cap i := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        Item5BranchPlacementLabel.emptyChildLabelMass X Y j F κ τ b (M * s) (keep i) k i (c i)
          (d.degree i) l else 0
    1 + KernelChart.z H ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows Y J F τ (keep i) k i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild Y J F τ (keep i) k i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
      Item5VacuumRootedLabel.parentMass X Y J d u v (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      (‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - h.1.val.toList.length))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro J H s I P g U cap hζ hc hregular htaylor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hgpos i : 0 < g i := by
    dsimp only [g]
    split
    · positivity
    · unfold sineBranchDegreeWeight
      positivity
  let price i := ENNReal.ofReal (g i)
  let normFactor i := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words i).length / 2)‖ₑ
  have hprice₀ i : price i ≠ 0 := (ENNReal.ofReal_pos.mpr (hgpos i)).ne'
  have hpriceTop i : price i ≠ ⊤ := ENNReal.ofReal_ne_top
  have hempty (i) (hi : i ∉ Set.range owner) : item5AllocationSlots owner i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a _
    exact hi ⟨a.val, a.property⟩
  have hordinary i (hi : i ∉ Set.range owner) :
      ∃ E : I i → ENNReal,
        (∀ (u : Pt) (z : ∀ t, I t) (x : P),
          let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
          let L := Item5VacuumRootedLabel.parentOrientations X J d owner z c i
          ENNReal.ofReal (L.elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i) ≤ E (z i)) ∧
        (∑' z, E z) ≤ cap i := by
    have hnil := hempty i hi
    have hselected : c i ∈ Item5CenteredState.selection D J [] := by
      let z (t : Fin (r + 1)) : I t := (⟨fun _ => ((0, JetMultiIndex.zero), 0), rfl⟩, fun _ => default)
      simpa only [hnil, List.map_nil] using hc z i
    obtain ⟨E, V, hV, hsum⟩ := Item5VacuumRootedLabel.inheritedEmptyChild_labelSlices_of_regularMass
      X Y j hH hΓ' d owner k i hnil c hselected F κ τ b (M * s) hb
      (mul_nonneg hM hs.le) (keep i) hζ (hregular i hi) (htaylor i hi)
    refine ⟨fun z => (price i)⁻¹ * V z, ?_, ?_⟩
    · intro u z x v L
      let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      let jet := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
      let move := ENNReal.ofReal (L.elim 1 (fun _ => M * s))
      have hsWord : S.word = [] := by
        unfold S item5RootedBranchChildRequest
        simp [hnil, Item5RemainderSlot.translateSources]
      have hsLegs : S.legs = Prod.fst ∘ (z i).1.val := rfl
      have hW : Item5VacuumRootedLabel.childRequestWeight S b s = price i * jet := by
        unfold Item5VacuumRootedLabel.childRequestWeight
        rw [hsWord, hsLegs, List.length_nil, engineeringDimension]
        simp only [price, g, ite_eq_right hi, jet, sineBranchDegreeWeight, Nat.cast_zero, sub_zero]
        rw [← ENNReal.ofReal_mul (by positivity)]
        rw [show -(2 - (S.degree : ℝ) / 2) = (S.degree : ℝ) / 2 - 2 by ring]
        congr 1
        let n := (d.family.words i).length
        let t := s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)
        change b ^ n / n.factorial * s ^ ((n : ℝ) / 2 - 2) * t =
          b ^ n * s ^ ((n : ℝ) / 2 - 2) / n.factorial * t
        rw [div_mul_eq_mul_div]
      have hmove : 0 ≤ L.elim 1 (fun _ => M * s) := by cases L <;> simp <;> positivity
      have hp := (hV h u z x).1
      change Item5VacuumRootedLabel.childRequestWeight S b s *
        Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i) ≤ E (z i) at hp
      rw [hW] at hp
      have hp' := (mul_le_mul_right hp move).trans (hV h u z x).2
      rw [ENNReal.ofReal_mul hmove]
      change move * jet * _ ≤ _
      calc
        _ = (price i)⁻¹ * (move * ((price i * jet) *
            Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i))) := by
          rw [show move * ((price i * jet) * Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i)) =
              price i * (move * jet * Item5VacuumRootedLabel.childMass X Y J d u v F κ τ i (keep i)) by ac_rfl,
            ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) (hpriceTop i), one_mul]
        _ ≤ _ := mul_le_mul_right hp' _
    · rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right hsum _).trans_eq ?_
      simp only [cap, ite_eq_right hi]
      change (price i)⁻¹ * (normFactor i * _) = normFactor i * (price i)⁻¹ * _
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  choose E hE using hordinary
  let empty (i : Fin (r + 1)) (z : I i) : ENNReal := if hi : i ∉ Set.range owner then E i hi z else 0
  let src (i : Fin (r + 1)) (x : Pt) (z : I i) :=
    (price i)⁻¹ * (normFactor i * packet9VacuumSourcedSlice d owner i (U i) κ b s x z)
  let B (i : Fin (r + 1)) (x : Pt) (z : I i) := if i ∈ Set.range owner then src i x z else empty i z
  refine packet9_vacuumInherited_testedSum_le_of_childMass X Y J d owner h c k F keep A
    hκ hRate hWide hθ hθ' h₁ hΓ hM hg B empty cap hc ?_ ?_ ?_ ?_
  · intro u z x i
    by_cases hi : i ∈ Set.range owner
    · let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        obtain ⟨a, ha⟩ := hi
        have hmem := item5AllocationSlots_mem owner i ⟨a, ha⟩
        intro hn
        exact List.not_mem_nil (hn ▸ List.mem_map_of_mem hmem)
      have hsword : S.word ≠ [] := by
        change List.map _ ((item5AllocationSlots owner i).map (z i).2) ≠ []
        exact fun he => hword (List.map_eq_nil_iff.mp he)
      have hci : c i = .regular := by simpa [Item5CenteredState.selection, hword] using hc z i
      have hL : Item5VacuumRootedLabel.parentOrientations X J d owner z c i = none := by
        unfold Item5VacuumRootedLabel.parentOrientations
        rw [hci]
        rfl
      have hre := packet9_vacuumInheritedSourcedChild_eq_pricedSlice X Y J d owner h c k i z x
        hH hΓ' u F κ τ hb.le (keep i) hci hsword hζ
      simp only [B, ite_eq_left hi, src, hL, Option.elim_none, one_mul]
      let W := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        Item5VacuumRootedLabel.childMass X Y J d u ⟨owner, ⟨h, c, .inl k⟩, z, x⟩ F κ τ i (keep i)
      have hread : price i * W =
          normFactor i * packet9VacuumSourcedSlice d owner i (U i) κ b s
            (item5BranchAbsolutePivot u z x i) (z i) := by
        have hp : price i = ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
            s ^ ((S.degree : ℝ) / 2)) := by simp only [price, g, ite_eq_left hi]; rfl
        rw [hp]
        exact hre
      change W ≤ (price i)⁻¹ * _
      rw [← hread, ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) (hpriceTop i), one_mul]
    · simpa only [B, empty, ite_eq_right hi, dite_eq_left hi] using (hE i hi).1 u z x
  · intro i hi x z
    have : IsEmpty (Fin (item5AllocationSlots owner i).length) :=
      ⟨fun a => by simpa [hempty i hi] using a.isLt⟩
    simp only [B, ite_eq_right hi, Finset.prod_of_isEmpty, mul_one, le_rfl]
  · intro i hi
    simpa only [empty, dite_eq_left hi] using (hE i hi).2
  · intro i hi
    simp only [B, ite_eq_left hi, src, cap]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
    rw [packet9_tsum_vacuumSourcedSlice d owner i (U i) A hb.le hs.le]
    exact le_of_eq (mul_left_comm _ _ _)

end TiltedIsing.Impl.RG.Weak51
end
