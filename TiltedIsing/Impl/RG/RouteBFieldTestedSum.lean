-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldParent
public import TiltedIsing.Impl.RG.RouteBVacuumTestedChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

import TiltedIsing.Impl.RG.RouteBFieldPins
import TiltedIsing.Impl.RG.RouteBFieldSourcedSlice
import TiltedIsing.Impl.RG.RouteBAllocatedTests

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorSum
import Mathlib.Tactic

/-! # Tested pivot sum for an inherited positive-field Wick branch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem fieldInherited_testedSum_le_of_childMass
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b t τ κWide c₁ cΓ M θ : ℝ} (hκ : 0 ≤ κ + τ)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell j)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M) :
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let V (z : ∀ i, I i) (x : P) : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
    let s := infraredScale D.shell j
    let L z := packet9FieldOrientations X j d pivot owner c z
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let U := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let mass u z x i := ∑' a, rootedRequestMass X Y j d pivot (V z x) F κ τ i (keep i) u a
    let charge (z : ∀ i, I i) i := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
      s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
    ∀ (B : ∀ i, Pt → I i → ENNReal) (ordinary : ∀ i, I i → ENNReal) (cap : Fin (r + 2) → ENNReal),
    let T (i : Fin (r + 2)) x (z : I i) := B i x z *
      ∏ b : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i b).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i b)))‖ₑ
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ (u : Pt) (z : ∀ i, I i) (x : P) i, charge z i * mass u z x i ≤
      B i (item5BranchAbsolutePivot u z x i) (z i)) →
    (∀ i ∉ Set.range owner, ∀ x z, T i x z ≤ ordinary i z) →
    (∀ i ∉ Set.range owner, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ Set.range owner, (∑' x, ∑' z, T i x z) ≤ cap i) →
    (∑' (u : Pt) (z : ∀ i, I i) (x : P),
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      rootedBranchFactor X Y j d pivot (V z x) κ b t τ 0 *
        (∏ i, mass u z x i) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      (U *
        ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro I P V s L N U mass charge B ordinary cap T hc hdom hfree hfreeSum hpinSum
  let K := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
  let rate := (κ + τ) * Real.sqrt (Real.sqrt 2)
  let row (z : ∀ i, I i) (k : Fin h.1.val.toList.length) :=
    packet9FieldNormalizedLine X j d.family pivot (owner 0) h (fun i => (z i).1) (L z) rate M (K.symm k)
  let point := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  let total := c₁ / s
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
    (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
  let C := U *
    ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))
  let costs (z : ∀ i, I i) (x : P) := ENNReal.ofReal (∏ v,
    row z (K v) (x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)))
  let test (u : Pt) (z : ∀ i, I i) (x : P) :=
    ∏ a, ‖A a (((item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)).2.val a)‖ₑ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hparent z := packet9_fieldParent_le_testedPivotRows X Y j d pivot π owner h c k z
    (κ := κ) (τ := τ) (b := b) (t := t) hκ hb ht hts hRate hWide hθ hθ' h₁ hΓ hM hg (hc z)
  have hrow₀ z t x : 0 ≤ row z t x := ((hparent z).1 (K.symm t)).1 x
  have hpoint₀ : 0 ≤ point := by unfold point; positivity
  have hfixed z (v : {v : Fin (r + 2) // v ≠ owner 0}) :
      ∀ x, row z (K v) x ≤ point := by
    intro x
    simpa only [row, Equiv.symm_apply_apply] using ((hparent z).1 v).2.2 x
  have hline z (v : {v : Fin (r + 2) // v ≠ owner 0}) :
      Summable (row z (K v)) ∧ (∑' x, row z (K v) x) ≤ total := by
    simpa only [row, Equiv.symm_apply_apply] using ((hparent z).1 v).2.1
  have hcharged (u : Pt) (z : ∀ i, I i) (x : P) :
      rootedBranchFactor X Y j d pivot (V z x) κ b t τ 0 *
        (∏ i, mass u z x i) *
        test u z x ≤ C * (((∏ i, B i (item5BranchAbsolutePivot u z x i) (z i)) *
          test u z x) * costs z x) := by
    as_aux_lemma =>
      have hp := (hparent z).2 x
      have hjets i : 0 ≤ (L z i).elim 1 (fun _ => M * s) *
          s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) := by
        cases L z i <;> simp only [Option.elim_none, Option.elim_some] <;> positivity
      have hgram : 0 ≤ (cΓ * s) ^ (d.pairs - h.1.val.toList.length) := by positivity
      have hweights : 0 ≤ ∏ i, (L z i).elim 1 (fun _ => M * s) *
          s ^ jetWordOrder (Prod.fst ∘ (z i).1.val) :=
        Finset.prod_nonneg fun i _ => hjets i
      let gram := (cΓ * s) ^ (d.pairs - h.1.val.toList.length)
      let jet := ∏ i, (L z i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)
      let lines := ∏ v, row z (K v) (x.val v.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))
      have hlines : costs z x = ENNReal.ofReal lines := rfl
      have hraw : rootedBranchFactor X Y j d pivot (V z x) κ b t τ 0 ≤
          U * ENNReal.ofReal (gram * jet * lines) := by
        simpa only [lines, row, Equiv.symm_apply_apply] using hp
      have hjet : ENNReal.ofReal jet = ∏ i, charge z i :=
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hjets i)
      rw [mul_assoc gram, ENNReal.ofReal_mul hgram, ENNReal.ofReal_mul hweights, hjet,
        ← hlines, ← mul_assoc] at hraw
      let M i := mass u z x i
      let N i := B i (item5BranchAbsolutePivot u z x i) (z i)
      change _ ≤ C * ((∏ i, charge z i) * costs z x) at hraw
      calc
        _ ≤ (C * ((∏ i, charge z i) * costs z x)) * (∏ i, M i) * test u z x := by
          gcongr
        _ = C * ((((∏ i, charge z i) * ∏ i, M i) * test u z x) * costs z x) := by ac_rfl
        _ = C * (((∏ i, charge z i * M i) * test u z x) * costs z x) := by
          rw [Finset.prod_mul_distrib]
        _ ≤ C * (((∏ i, N i) * test u z x) * costs z x) := by
          gcongr with i
          exact hdom u z x i
  have hsum := packet9_pinnedWickChildren_parentMass_le d.family pivot owner
    h.1.val h.1.property row (fun _ => point) (fun _ => total) hrow₀ (fun _ => hpoint₀)
    B A ordinary cap (fun z v _ => hfixed z v) (fun z v _ => hline z v)
    hfree hfreeSum hpinSum
  refine (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_le_tsum fun x => hcharged u z x).trans ?_
  simp only [ENNReal.tsum_mul_left]
  exact mul_le_mul_right hsum C

/-- Sum the original inherited positive-field branch over its restored
pivots. Each sourced child keeps its allocated ordered tests. An empty
child uses its translation-independent ordinary rows, with the sine
displacement price on its original component. -/
theorem packet9_fieldInherited_testedSum_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (F : Item5Cutoff) (keep : Fin (r + 2) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b t κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ + τ)
    (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell (j + 1))
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hH : Y.history (j + 1) = X.history (j + 1)) (hΓ' : Y.source (j + 1) = X.source (j + 1))
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M) :
    let J := j + 1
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
      let p := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      rootedBranchFactor X Y J d pivot v κ b t τ 0 *
        (∏ i, (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a)) *
        ∏ a, ‖A a (p.2.val a)‖ₑ) ≤
      (E *
        ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 2) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro J H s I P N E g U cap hζ hc hregular htaylor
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
          let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
          let L := L z i
          ENNReal.ofReal (L.elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            (∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a) ≤ E (z i)) ∧
        (∑' z, E z) ≤ cap i := by
    have hnil := hempty i hi
    have hselected : c i ∈ Item5CenteredState.selection D J [] := by
      let z (t : Fin (r + 2)) : I t := (⟨fun _ => ((0, JetMultiIndex.zero), 0), rfl⟩, fun _ => default)
      simpa only [hnil, List.map_nil] using hc z i
    obtain ⟨E, V, hV, hsum⟩ := rootedRequestMass_empty_env_and_colorSum_of_regularMass
      X Y j hH.symm hΓ'.symm d pivot owner k i hnil c hselected F κ τ b (M * s) hb
      (mul_nonneg hM hs.le) (keep i) hζ (hregular i hi) (htaylor i hi)
    refine ⟨fun z => (price i)⁻¹ * V z, ?_, ?_⟩
    · intro u z x v Lo
      let l := Prod.fst ∘ (z i).1.val
      let jet := ENNReal.ofReal (s ^ jetWordOrder l)
      let move := ENNReal.ofReal (Lo.elim 1 (fun _ => M * s))
      let B := ∑' a, rootedRequestMass X Y J d pivot v F κ τ i (keep i) u a
      have hj := congrArg jetWordOrder (relativeOccurrence_childLegs d.family pivot owner z i)
      obtain ⟨hBound, hMove⟩ := hV π h z x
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
      simp only [cap, ite_eq_right hi]
      change (price i)⁻¹ * (normFactor i * _) = normFactor i * (price i)⁻¹ * _
      exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  choose E hE using hordinary
  let empty (i : Fin (r + 2)) (z : I i) : ENNReal := if hi : i ∉ Set.range owner then E i hi z else 0
  let src (i : Fin (r + 2)) (x : Pt) (z : I i) :=
    (price i)⁻¹ * (normFactor i * packet9FieldSourcedSlice d pivot owner i (U i) κ b s x z)
  let B (i : Fin (r + 2)) (x : Pt) (z : I i) := if i ∈ Set.range owner then src i x z else empty i z
  refine fieldInherited_testedSum_le_of_childMass X Y J d pivot π owner h c k F keep A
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
      have hre := packet9_fieldInheritedSourcedRequest_pricedSlice X Y J d pivot v k i
        rfl hH.symm hΓ'.symm u F κ τ b hb.le (keep i) hci hsword hζ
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

/-- The tested fixed-history estimate applies to the actual positive
Wick columns on the common cutoff. Every test stays on the source edge
restored by the ordered allocation. -/
theorem packet9_fieldInherited_testedColumns_le_of_labelSlices
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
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
    (hH : Y.history (j + 1) = X.history (j + 1)) (hΓ' : Y.source (j + 1) = X.source (j + 1))
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M) :
    let keep := fun (_ : Fin (r + 2)) (_ : List (Option ℕ)) => True
    let J := j + 1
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
  intro keep J H s I P N E g U cap hζ hc hregular htaylor
  exact (ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z =>
    ENNReal.tsum_le_tsum fun x => packet9_testedOriginalFieldColumns_le_rootedRequestSums
      X Y J d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ u F A hκ hb.le ht τ).trans
    (packet9_fieldInherited_testedSum_le_of_labelSlices X Y j d pivot π owner h c k F keep A
      hb (add_nonneg hκ hτ) ht.le hts hRate hWide hθ hθ' h₁ hΓ hM hH hΓ' hg hζ hc hregular htaylor)

end TiltedIsing.Impl.RG.Weak51
end
