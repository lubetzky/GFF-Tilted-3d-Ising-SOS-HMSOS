-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceTestedPivots
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceSourcedChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyColor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorSum
import TiltedIsing.Impl.RG.RouteBFieldSourcedSlice
import Mathlib.Tactic

/-! # Ordered tests on the fresh covariance children -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Use the new prefix for every covariance child. The sourced children
keep their original ordered tests, and the empty children use the
translation-independent colour envelopes on that prefix. -/
theorem packet9_fieldCovariance_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
    (sibling : Fin (r + 2) → Fin (r + 2)) (hsibling : ∀ i, i ≠ sibling i)
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (C : ENNReal) :
    let J := j + 1
    let H : Hist J := fun a => Y.history a.val
    let s := infraredScale D.shell J
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let g i :=
      let n := (d.family.words i).length
      if i ∈ Set.range owner then b ^ n / n.factorial * s ^ ((n : ℝ) / 2)
      else sineBranchDegreeWeight b s n
    let U i := packet9SourcedCutoffInput (D := D) H (Y.source J) F τ (keep i)
      (Y.addressRemainder J)
    let cap i := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words i).length / 2)‖ₑ *
      (ENNReal.ofReal (g i))⁻¹ * if i ∈ Set.range owner then
        ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
          (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
      else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        Item5BranchPlacementLabel.emptyChildLabelMass Y Y j F κ τ b (M * s) (keep i) (sibling i) i (c i)
          (d.degree i) l else 0
    1 + KernelChart.z H ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (Y.inheritedOrdinaryRegularRows Y J F τ (keep i) (sibling i) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => Y.inheritedTaylorChild Y J F τ (keep i) (sibling i) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
      (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
    ∀ (parent : (∀ i, I i) → P → ENNReal)
      (row : (∀ i, I i) → Fin h.1.val.toList.length → Pt → ℝ)
      (point total : Fin h.1.val.toList.length → ℝ),
    let costs (z : ∀ i, I i) (x : P) := ENNReal.ofReal (∏ v,
      row z (K v) (x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)))
    (∀ z k x, 0 ≤ row z k x) →
    (∀ k, 0 ≤ point k) →
    (∀ z (v : {v : Fin (r + 2) // v ≠ owner 0}), v.val ∈ Set.range owner →
      ∀ x, row z (K v) x ≤ point (K v)) →
    (∀ z (v : {v : Fin (r + 2) // v ≠ owner 0}), v.val ∉ Set.range owner →
      Summable (row z (K v)) ∧ (∑' x, row z (K v) x) ≤ total (K v)) →
    (∀ z x, parent z x ≤
      C * ((∏ i, ENNReal.ofReal ((packet9FieldOrientations X J d pivot owner c z i).elim 1
        (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))) * costs z x)) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      parent z x *
        (∏ i, (∑' a, rootedRequestMass X Y J d pivot ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
          F κ τ i (keep i) u a)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      C * ((∏ i, cap i) *
        (ENNReal.ofReal (∏ v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            point (K v.val)) *
          ENNReal.ofReal (∏ v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner},
            total (K v.val)))) := by
  intro J H s I P g U cap hζ hc hregular htaylor K G parent row point total costs
    hrow hpoint₀ hpoint hline hparent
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
  let L (z : ∀ i, I i) := packet9FieldOrientations X J d pivot owner c z
  have hordinary i (hi : i ∉ Set.range owner) :
      ∃ E : I i → ENNReal,
        (∀ (u : Pt) (z : ∀ t, I t) (x : P),
          let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
          let L := L z i
          ENNReal.ofReal (L.elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a) ≤ E (z i)) ∧
        (∑' z, E z) ≤ cap i := by
    have hnil := hempty i hi
    have hselected : c i ∈ Item5CenteredState.selection D J [] := by
      let z (t : Fin (r + 2)) : I t := (⟨fun _ => ((0, JetMultiIndex.zero), 0), rfl⟩, fun _ => default)
      simpa only [hnil, List.map_nil] using hc z i
    obtain ⟨E, V, hV, hsum⟩ := rootedRequestMass_emptyCovariance_env_and_colorSum_of_regularMass
      X Y j d pivot owner (sibling i) i (hsibling i) hnil c hselected F κ τ b (M * s) hb
      (mul_nonneg hM hs.le) (keep i) hζ (hregular i hi) (htaylor i hi)
    refine ⟨fun z => (price i)⁻¹ * V z, ?_, ?_⟩
    · intro u z x v Lo
      let l := Prod.fst ∘ (z i).1.val
      let jet := ENNReal.ofReal (s ^ jetWordOrder l)
      let move := ENNReal.ofReal (Lo.elim 1 (fun _ => M * s))
      let B := ∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a
      have hj := congrArg jetWordOrder (relativeOccurrence_childLegs d.family pivot owner z i)
      obtain ⟨hBound, hMove⟩ := hV π h z x mark
      dsimp only [Function.comp_def] at hBound hMove
      have hg₀ : 0 ≤ sineBranchDegreeWeight b s (d.family.words i).length := by
        unfold sineBranchDegreeWeight
        positivity
      rw [hj, ENNReal.ofReal_mul hg₀] at hBound
      have henv : price i * jet * B ≤ E (z i) := by
        have hp := hBound.tsum_le u
        rw [ENNReal.tsum_mul_left] at hp
        simpa only [B, price, jet, g, ite_eq_right hi] using hp
      have he : 0 ≤ Lo.elim 1 (fun _ => M * s) := by cases Lo <;> simp <;> positivity
      have hOrient : L z i = packet9FieldOrientations Y J d pivot owner c z i := by
        unfold L packet9FieldOrientations
        generalize c i = v
        cases v <;> first
          | rfl
          | (simp only [Item5CenteredState.component, item5CenteredChild]; split <;> rfl)
      have hMove' : move * E (z i) ≤ V (z i) := by
        simpa only [move, Lo, hOrient, packet9FieldOrientations, hnil, List.map_nil] using hMove
      rw [ENNReal.ofReal_mul he]
      change move * jet * B ≤ _
      calc
        _ = (price i)⁻¹ * (move * (price i * jet * B)) := by
          rw [show move * (price i * jet * B) = price i * (move * jet * B) by ac_rfl,
            ← mul_assoc, ENNReal.inv_mul_cancel (hprice₀ i) (hpriceTop i), one_mul]
        _ ≤ _ := mul_le_mul_right ((mul_le_mul_right henv move).trans hMove') _
    · rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right hsum _).trans_eq ?_
      simp only [cap, ite_eq_right hi]
      change (price i)⁻¹ * (normFactor i * _) = normFactor i * (price i)⁻¹ * _
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  choose E hE using hordinary
  let empty (i : Fin (r + 2)) (z : I i) : ENNReal := if hi : i ∉ Set.range owner then E i hi z else 0
  let src (i : Fin (r + 2)) (x : Pt) (z : I i) :=
    (price i)⁻¹ * (normFactor i * packet9FieldSourcedSlice d pivot owner i (U i) κ b s x z)
  let B (i : Fin (r + 2)) (x : Pt) (z : I i) := if i ∈ Set.range owner then src i x z else empty i z
  refine packet9_fieldCovariance_testedSum_le_of_childMass X Y J d pivot π owner h c mark F keep A
    κ τ M C parent B empty cap row point total hrow hpoint₀ hpoint hline hparent ?_ ?_ ?_ ?_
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
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
      have hre := packet9_fieldCovarianceSourcedRequest_pricedSlice X Y J d pivot π owner h c z x mark i
        u F κ τ b hb.le (keep i) hci hsword hζ
      simp only [B, ite_eq_left hi, src]
      change ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
        s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) * _ ≤ _
      rw [hL]
      simp only [Option.elim_none, one_mul]
      let W := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
        (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a)
      have hread : price i * W =
          normFactor i * packet9FieldSourcedSlice d pivot owner i (U i) κ b s
            (item5BranchAbsolutePivot u z x i) (z i) := by
        have hprice : price i = ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
            s ^ ((S.degree : ℝ) / 2)) := by simp only [price, g, ite_eq_left hi]; rfl
        rw [hprice]
        unfold W
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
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
    rw [packet9_tsum_fieldSourcedSlice d pivot owner i (U i) A hb.le hs.le]
    exact le_of_eq (mul_left_comm _ _ _)

end TiltedIsing.Impl.RG.Weak51
end
