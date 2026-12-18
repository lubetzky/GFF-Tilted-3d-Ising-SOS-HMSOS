-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSourcedLocal
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshOrdinaryChild

import all TiltedIsing.Impl.RG.RouteBFieldTestedSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.RouteBFieldPins
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySlices
import Mathlib.Tactic

/-! # Tested pivot sum at a fresh positive-field child -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Bound the original cutoff's placement sum for a selected child at the
current chronological switch. Sourced children retain their ordered tests
and source-free children use their relative label arrays. The colour bound
uses one common divisor and one degree allowance per child. -/
theorem packet9_fieldBirth_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P₀ Q₀ : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b t κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell (j + 1))
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)

    (hg : D.item5ShellControl (j + 1) ((P₀.replaceBefore Q₀ (j + 1)).paired (j + 1)) κWide c₁ cΓ M) :
    let J := j + 1
    let X := P₀.replaceBefore Q₀ J
    let Y := P₀.replaceBefore Q₀ (J + 1)
    let Z i := if i < k then Y else X
    let K (V : Item5PrimitivePrefix D) : Hist J := fun a => V.history a.val
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z (K Y)
    let U i := if i = k then packet9SourcedBirthCutoffInput X Y J F τ (fun _ => True)
      else packet9SourcedCutoffInput (D := D) (K (Z i)) ((Z i).source J) F τ (fun _ => True)
        ((Z i).addressRemainder J)
    let A₀ i := fun a : Fin (item5AllocationSlots owner i).length =>
      A (item5AllocationSlotsEquiv owner i a).val
    let C i := ∑ l, if d.mask i l then
      if i = k then
        packet9TestedCoverLabelMass ((Item5CenteredState.localState D).prepared H
          (fun e v w => Y.source J e v w - X.source J e v w)) (A₀ i) κ b s l +
        ENNReal.ofReal (18 * ‖ξ - ζ‖) *
          packet9TestedCoverLabelMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
            (X.addressRemainder J)) (A₀ i) κ b s l
      else packet9TestedCoverLabelMass (U i) (A₀ i) κ b s l
      else 0
    let cap i := ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
      if i ∈ Set.range owner then C i
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        if i = k then emptyBirthSelectedLabelMass X H (K Y) F κ τ b (M * s) (fun _ => True)
          (c i) (d.degree i) l
        else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M * s) (fun _ => True) k i (c i)
          (d.degree i) l
        else 0
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (k ∉ Set.range owner → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      rootedBranchFactor X Y J d pivot v κ b t τ 0 *
        (∏ i, (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (fun _ => True) u a)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      (E *
        ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro J X Y Z K H s I P N E g ζ ξ U A₀ C cap hlo hmax hξlo hξmax hc hselectedMass hregular
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hlo)
  have hzlo (i : Fin (r + 2)) : (95 / 96 : ℝ) ≤ ‖1 + KernelChart.z (K (Z i))‖ := by
    unfold Z
    split
    · exact hξlo
    · exact hlo
  have hzmax (i : Fin (r + 2)) : ‖1 + KernelChart.z (K (Z i))‖ ≤ (97 / 96 : ℝ) := by
    unfold Z
    split
    · exact hξmax
    · exact hmax
  have hz (i : Fin (r + 2)) : 1 + KernelChart.z (K (Z i)) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le (hzlo i))
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hgpos i : 0 < g i := by
    dsimp only [g]
    split
    · positivity
    · unfold sineBranchDegreeWeight
      positivity
  let price i := ENNReal.ofReal (g i)
  let normFactor i := ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ
  let sourceNorm i : ENNReal :=
    if i = k then 1 else ‖(1 + KernelChart.z (K (Z i)))⁻¹ ^ ((d.family.words i).length / 2)‖ₑ
  have hprice₀ i : price i ≠ 0 := (ENNReal.ofReal_pos.mpr (hgpos i)).ne'
  have hpriceTop i : price i ≠ ⊤ := ENNReal.ofReal_ne_top
  have hempty (i) (hi : i ∉ Set.range owner) : item5AllocationSlots owner i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a _
    exact hi ⟨a.val, a.property⟩
  let L (z : ∀ i, I i) := packet9FieldOrientations X J d pivot owner c z
  have hordinary i (hi : i ∉ Set.range owner) :
      ∃ E : I i → ENNReal,
        (∀ (u : Pt) (z : ∀ t, I t) (x : P),
          let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
          let L := L z i
          ENNReal.ofReal (L.elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (fun _ => True) u a) ≤ E (z i)) ∧
        (∑' z, E z) ≤ cap i := by
    have hnil := hempty i hi
    have hselected : c i ∈ Item5CenteredState.selection D J [] := by
      let z (t : Fin (r + 2)) : I t := (⟨fun _ => ((0, JetMultiIndex.zero), 0), rfl⟩, fun _ => default)
      simpa only [hnil, List.map_nil] using hc z i
    have hdegree :
        b ^ (d.family.words i).length / (d.family.words i).length.factorial *
          s ^ (-engineeringDimension (d.family.words i).length (item5AllocationSlots owner i).length) =
            sineBranchDegreeWeight b s (d.family.words i).length := by
      rw [hnil, List.length_nil]
      unfold engineeringDimension sineBranchDegreeWeight
      ring_nf
    have hSlices :
        ∃ E V : I i → ENNReal,
          (∑' z, V z) ≤ price i * cap i ∧
          ∀ (z : ∀ i, I i) (x : P),
            let α a := (jetKernelOneStepRelativeOccurrence d.family pivot (fun i => (z i).1) a).1
            let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
            let e := ENNReal.ofReal (b ^ (d.family.words i).length / (d.family.words i).length.factorial *
              s ^ (-engineeringDimension (d.family.words i).length (item5AllocationSlots owner i).length) *
              s ^ jetWordOrder (α ∘ (d.family.words i).get))
            Env (fun u p => e * rootedRequestMass X Y J d pivot v F κ τ i (fun _ => True) u p) (E (z i)) ∧
              ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s)) * E (z i) ≤ V (z i) := by
      by_cases hik : i = k
      · subst i
        obtain ⟨E, V, hsum, hrow⟩ := emptyBirthSelectedLabelSlices_of_regularMass P₀ Q₀ j d pivot
          owner k hnil c F κ τ b (M * s) hb (mul_nonneg hM hs.le) (fun _ => True)
          hlo hξlo hmax (hselectedMass hi)
        refine ⟨E, V, ?_, fun z x => ?_⟩
        · refine hsum.trans_eq ?_
          simp only [cap, ite_eq_right hi, ite_true, ← mul_assoc]
          rw [show price k * normFactor k * (price k)⁻¹ = normFactor k by
            rw [mul_comm (price k), mul_assoc, ENNReal.mul_inv_cancel (hprice₀ k) (hpriceTop k), mul_one]]
        · exact hrow π h z x
      · obtain ⟨E, V, hsum, hrow⟩ := emptyBirthSiblingLabelSlices_of_regularMass X Y j d pivot
          owner k i hik hnil c hselected F κ τ b (M * s) hb (mul_nonneg hM hs.le) (fun _ => True)
          hζ (hzlo i) (hzmax i) hmax (hregular i hi hik)
        refine ⟨E, V, ?_, fun z x => ?_⟩
        · refine hsum.trans_eq ?_
          simp only [cap, ite_eq_right hi, ite_eq_right hik, ← mul_assoc]
          rw [show price i * normFactor i * (price i)⁻¹ = normFactor i by
            rw [mul_comm (price i), mul_assoc, ENNReal.mul_inv_cancel (hprice₀ i) (hpriceTop i), mul_one]]
        · exact hrow π h z x
    obtain ⟨E, V, hsum, hV⟩ := hSlices
    refine ⟨fun z => (price i)⁻¹ * V z, ?_, ?_⟩
    · intro u z x v Lo
      let l := Prod.fst ∘ (z i).1.val
      let jet := ENNReal.ofReal (s ^ jetWordOrder l)
      let move := ENNReal.ofReal (Lo.elim 1 (fun _ => M * s))
      let B := ∑' a, rootedRequestMass X Y J d pivot v F κ τ i (fun _ => True) u a
      have hj := congrArg jetWordOrder (relativeOccurrence_childLegs d.family pivot owner z i)
      obtain ⟨hBound, hMove⟩ := hV z x
      dsimp only [Function.comp_def] at hBound hMove
      have hg₀ : 0 ≤ sineBranchDegreeWeight b s (d.family.words i).length := by
        unfold sineBranchDegreeWeight
        positivity
      rw [hdegree, hj, ENNReal.ofReal_mul hg₀] at hBound
      have henv : price i * jet * B ≤ E (z i) := by
        have hp := hBound.tsum_le u
        rw [ENNReal.tsum_mul_left] at hp
        simpa only [B, price, jet, g, ite_eq_right hi] using hp
      have he : 0 ≤ Lo.elim 1 (fun _ => M * s) := by
        cases Lo
        · exact zero_le_one
        · exact mul_nonneg hM hs.le
      have hMove' : move * E (z i) ≤ V (z i) := by
        simpa only [move, Lo, L, packet9FieldOrientations, hnil, List.map_nil] using hMove
      rw [ENNReal.ofReal_mul he]
      change move * jet * B ≤ _
      calc
        _ = (price i)⁻¹ * (move * (price i * jet * B)) := by
          rw [show move * (price i * jet * B) = price i * (move * jet * B) by ac_rfl,
            ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) (hpriceTop i), one_mul]
        _ ≤ _ := mul_le_mul_right ((mul_le_mul_right henv move).trans hMove') _
    · rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right hsum _).trans_eq ?_
      rw [← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) (hpriceTop i), one_mul]
  choose E hE using hordinary
  let empty (i : Fin (r + 2)) (z : I i) : ENNReal := if hi : i ∉ Set.range owner then E i hi z else 0
  let src (i : Fin (r + 2)) (x : Pt) (z : I i) :=
    (price i)⁻¹ * (sourceNorm i * packet9FieldSourcedSlice d pivot owner i (U i) κ b s x z)
  let B (i : Fin (r + 2)) (x : Pt) (z : I i) := if i ∈ Set.range owner then src i x z else empty i z
  refine fieldInherited_testedSum_le_of_childMass X Y J d pivot π owner h c k F (fun _ _ => True) A
    hκ hb.le ht hts hRate hWide hθ hθ' h₁ hΓ hM hg B empty cap hc ?_ ?_ ?_ ?_
  · intro u z x i
    by_cases hi : i ∈ Set.range owner
    · let S := item5RootedBranchChildRequest d.family pivot owner u z x i
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        obtain ⟨a, ha⟩ := hi
        have hmem := item5AllocationSlots_mem owner i ⟨a, ha⟩
        intro hn
        exact List.not_mem_nil (hn ▸ List.mem_map_of_mem hmem)
      have hsword : S.word ≠ [] := by
        change List.map _ ((item5AllocationSlots owner i).map (z i).2) ≠ []
        exact fun he => hword (List.map_eq_nil_iff.mp he)
      have hci : c i = .regular := by simpa [Item5CenteredState.selection, hword] using hc z i
      have hL : L z i = none := by unfold L packet9FieldOrientations; rw [hci]; rfl
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      simp only [B, ite_eq_left hi, src]
      change ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
        s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) * _ ≤ _
      rw [hL]
      simp only [Option.elim_none, one_mul]
      let W := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (fun _ => True) u a)
      have hread : price i * W =
          sourceNorm i * packet9FieldSourcedSlice d pivot owner i (U i) κ b s
            (item5BranchAbsolutePivot u z x i) (z i) := by
        have hprice : price i = ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
            s ^ ((S.degree : ℝ) / 2)) := by simp only [price, g, ite_eq_left hi]; rfl
        rw [hprice]
        unfold W
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        change ENNReal.ofReal (b ^ S.degree / S.degree.factorial * s ^ ((S.degree : ℝ) / 2) *
          s ^ jetWordOrder S.legs) * _ = _
        by_cases hik : i = k
        · subst i
          simpa only [sourceNorm, U, ite_self, ite_true, one_mul] using
            packet9_fieldBirthSourcedRequest_pricedSlice P₀ Q₀ J d pivot v k rfl u F κ τ b
              hb.le (fun _ => True) hci hsword
        · simp only [sourceNorm, U, ite_eq_right hik]
          have hr := packet9_fieldBirthSiblingRequest_pricedSlice X Y J d pivot v k i rfl hik u F κ τ b
            hb.le (fun _ => True) hci hsword (hz i)
          exact hr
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
    rw [packet9_tsum_fieldSourcedSlice d pivot owner i (U i) A hb.le hs.le]
    have hn := d.length i
    have hlabel :
        sourceNorm i * (∑ l, if d.mask i l then
          packet9TestedCoverLabelMass (U i) (A₀ i) κ b s l else 0) ≤
        normFactor i * ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * C i := by
      by_cases hik : i = k
      · subst i
        simp only [sourceNorm, ite_true, one_mul, C, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hm : d.mask k l
        · simp only [hm, ite_true, U]
          rw [← hn]
          have hcast {o : ℕ} (B : Fin o → CoefficientRgEdge → ℂ) (ho : o ≠ 0) :
              packet9TestedCoverLabelMass (packet9SourcedBirthCutoffInput X Y J F τ (fun _ => True)) B κ b s l ≤
                normFactor k * ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.family.words k).length) *
                  (packet9TestedCoverLabelMass ((Item5CenteredState.localState D).prepared H
                    (fun e v w => Y.source J e v w - X.source J e v w)) B κ b s l +
                  ENNReal.ofReal (18 * ‖ξ - ζ‖) *
                    packet9TestedCoverLabelMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
                      (X.addressRemainder J)) B κ b s l) := by
            obtain ⟨o, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ho
            exact packet9_freshSourcedLabelMass_le_normalized X Y J o _ F τ B l hb.le hs.le hlo hξlo hmax
          apply hcast
          obtain ⟨a, ha⟩ := hi
          exact Nat.ne_of_gt (List.length_pos_of_mem (item5AllocationSlots_mem owner k ⟨a, ha⟩))
        · simp only [hm, ite_false, mul_zero, le_refl]
      · have hnf := item5_birthSiblingNormalizer_enorm_le (hzlo i) hζ hmax (d.family.words i).length
        rw [hn] at hnf
        simpa only [C, ite_eq_right hik, sourceNorm, normFactor, hn] using
          mul_le_mul' hnf (show (∑ l, if d.mask i l then
            packet9TestedCoverLabelMass (U i) (A₀ i) κ b s l else 0) ≤ _ from le_rfl)
    exact (mul_le_mul_right hlabel (price i)⁻¹).trans_eq (by dsimp only [price, normFactor]; ac_rfl)

/-- The fixed-colour birth bound applies to the original cutoff columns.
The source tests are evaluated on the edges restored by the same allocation. -/
theorem packet9_fieldBirth_testedColumns_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (P₀ Q₀ : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b t κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (ht : 0 < t) (hts : t ≤ infraredScale D.shell (j + 1))
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)

    (hg : D.item5ShellControl (j + 1) ((P₀.replaceBefore Q₀ (j + 1)).paired (j + 1)) κWide c₁ cΓ M) :
    let J := j + 1
    let X := P₀.replaceBefore Q₀ J
    let Y := P₀.replaceBefore Q₀ (J + 1)
    let Z i := if i < k then Y else X
    let K (V : Item5PrimitivePrefix D) : Hist J := fun a => V.history a.val
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z (K Y)
    let U i := if i = k then packet9SourcedBirthCutoffInput X Y J F τ (fun _ => True)
      else packet9SourcedCutoffInput (D := D) (K (Z i)) ((Z i).source J) F τ (fun _ => True)
        ((Z i).addressRemainder J)
    let A₀ i := fun a : Fin (item5AllocationSlots owner i).length =>
      A (item5AllocationSlotsEquiv owner i a).val
    let C i := ∑ l, if d.mask i l then
      if i = k then
        packet9TestedCoverLabelMass ((Item5CenteredState.localState D).prepared H
          (fun e v w => Y.source J e v w - X.source J e v w)) (A₀ i) κ b s l +
        ENNReal.ofReal (18 * ‖ξ - ζ‖) *
          packet9TestedCoverLabelMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
            (X.addressRemainder J)) (A₀ i) κ b s l
      else packet9TestedCoverLabelMass (U i) (A₀ i) κ b s l
      else 0
    let cap i := ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
      if i ∈ Set.range owner then C i
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        if i = k then emptyBirthSelectedLabelMass X H (K Y) F κ τ b (M * s) (fun _ => True)
          (c i) (d.degree i) l
        else emptyChildLabelMass (Z i) (Z i) j F κ τ b (M * s) (fun _ => True) k i (c i)
          (d.degree i) l
        else 0
    (95 / 96 : ℝ) ≤ ‖ζ‖ → ‖ζ‖ ≤ 97 / 96 →
    (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ξ‖ ≤ 97 / 96 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (k ∉ Set.range owner → Item5OrdinaryRow.mass
      (emptyBirthPredecessorRows X J F τ (fun _ => True)) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, i ≠ k → Item5OrdinaryRow.mass
      ((Z i).inheritedOrdinaryRegularRows (Z i) J F τ (fun _ => True) k i) κ b s s < ⊤) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      let a₀ := (rootedEquiv (u := 0) pivot).symm v
      ∑' w : (childFamily X Y J d a₀).Ix,
        item5RelativeOccurrenceRow (X.sourceWickAddresses Y J false)
          (D.item5PositiveAddressTransport.wick X Y J false m) F
          (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u
          (originalColumn X Y J d a₀ w) * ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      (E *
        ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro J X Y Z K H s I P N E g ζ ξ U A₀ C cap hlo hmax hξlo hξmax hc hselectedMass hregular
  exact (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_le_tsum fun x => packet9_testedOriginalFieldColumns_le_rootedRequestSums
      X Y J d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ u F A hκ hb.le ht τ).trans
    (packet9_fieldBirth_testedSum_le_of_labelSlices P₀ Q₀ j d pivot π owner h c k F A
      hb (add_nonneg hκ hτ) ht.le hts hRate hWide hθ hθ' h₁ hΓ hM hg
      hlo hmax hξlo hξmax hc hselectedMass hregular)

end TiltedIsing.Impl.RG.Weak51
end
