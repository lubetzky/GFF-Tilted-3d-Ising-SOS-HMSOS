-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedSpatial
public import TiltedIsing.Impl.RG.RouteBFieldCountedColumns

import TiltedIsing.Impl.RG.RouteBFieldColor
import TiltedIsing.Impl.RG.RouteBFieldEngineering
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchGate
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFibre
import Mathlib.Tactic

/-! # The canonical colour factor of a tested untouched column -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Normalize a complete untouched Wick history in the units used by
the canonical colour count. The pin price remains with the allocation,
so it can be spent using the strict subword bounds. -/
theorem packet9_untouched_testedColumns_le_colorFactor
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivots : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M) :
    let keep := fun (_ : Fin (r + 2)) (_ : List (Option ℕ)) => True
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let pivot := pivots r d
    let I i := Item5ChildAllocation (L := JetLeg) d.family pivot owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let U i := packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i) (X.addressRemainder J)
    let ordinary i := emptyChildLabelMass X X j F κ τ b (M * s) (keep i) (owner 0) i (c i)
    let cap := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    ζ ≠ 0 →
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X J F τ (keep i) (owner 0) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild X J F τ (keep i) (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
    (∑' (u : Pt) (z : ∀ i, I i) (x : P), ∑' w,
      packet9UntouchedCountedColumnMass X J pivots owner c A F κ b τ s t d π h u z x w) ≤
      ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
          (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then cap i (d.degree i) l else 0 := by
  intro keep J H s pivot I P t ζ p word alloc U ordinary cap hζ hc hreg hTaylor
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos hs (by norm_num)
  have hts : t ≤ s := by dsimp [t]; linarith
  have htree : h.1.val.toList.length = r + 1 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  let n i := (d.family.words i).length
  let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
    else sineBranchDegreeWeight b s (n i)
  have hgpos (i) : 0 < g i := by unfold g sineBranchDegreeWeight; split <;> positivity
  let R i := ‖ζ⁻¹ ^ (n i / 2)‖ * (g i)⁻¹
  let C i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then cap i (d.degree i) l else 0
  let B i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹ *
    if i ∈ Set.range owner then
      ∑ l, if d.mask i l then packet9TestedCoverLabelMass (U i)
        (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s l else 0
    else ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then ordinary i (d.degree i) l else 0
  have hB (i) : B i = ENNReal.ofReal (R i) * C i := by
    have hr : ENNReal.ofReal (R i) = ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹ := by
      unfold R
      rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_inv_of_pos (hgpos i), ofReal_norm]
    rw [hr]
    unfold B C
    congr 1
    by_cases hi : i ∈ Set.range owner
    · have heven : Even (d.degree i) := by
        obtain ⟨a, ha⟩ := d.even i
        exact ⟨a - 1, by omega⟩
      simp only [hi, ite_true, cap, packet9AllocatedCoverLabelMass, heven]
      exact packet9_fieldTestedCoverMask_sum_eq d i (U i)
        (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
    · simp only [hi, ite_false, cap, packet9AllocatedCoverLabelMass]
  let V : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
  let W := b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))
  let E := (d.external.factorial : ℝ)⁻¹ * W * ‖V‖
  let E' := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal W * ‖V‖ₑ
  let gram := (cΓ * s) ^ (d.pairs - (r + 1))
  let O := t ^ (2 - ((m + 1 : ℕ) : ℝ))
  let S (v : {v : Fin (r + 2) // v ≠ owner 0}) := v.val ∈ Set.range owner
  let a := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
  let l := c₁ / s
  let L := ∏ v, if S v then a else l
  let L' := ENNReal.ofReal (∏ _v : {v // S v}, a) * ENNReal.ofReal (∏ _v : {v // ¬ S v}, l)
  have hE : E' = ENNReal.ofReal E := by
    unfold E' E
    have hf : 0 < (d.external.factorial : ℝ) := by positivity
    have hW : 0 ≤ W := by unfold W; positivity
    rw [← ofReal_norm V, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hf,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hf.le), ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hf.le) hW)]
  have hL : L' = ENNReal.ofReal L := by
    unfold L' L
    have ha : 0 ≤ a := by unfold a; positivity
    rw [show (∏ _v : {v // S v}, a) = ∏ v : {v // S v}, if S v.val then a else l by
      exact Finset.prod_congr rfl fun v _ => (ite_eq_left v.property).symm,
      show (∏ _v : {v // ¬ S v}, l) = ∏ v : {v // ¬ S v}, if S v.val then a else l by
        exact Finset.prod_congr rfl fun v _ => (ite_eq_right v.property).symm,
      ← ENNReal.ofReal_mul (by exact Finset.prod_nonneg fun v _ => by rw [ite_eq_left v.property]; exact ha),
      ← Fintype.prod_subtype_mul_prod_subtype S]
  have hsum := packet9_untouched_testedSum_le_of_labelSlices X j d pivot π owner h c F keep A
    hb (add_nonneg hκ hτ) ht.le hts hRate hWide hθ hθ' h₁.le hΓ.le hM hg hζ hc hreg hTaylor
  let rows (u : Pt) (z : ∀ i, I i) (x : P) :=
    ∑' w, packet9UntouchedCountedColumnMass X J pivots owner c A F κ b τ s t d π h u z x w
  let products (u : Pt) (z : ∀ i, I i) (x : P) :=
    let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
    let q := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
    rootedBranchFactor X X J d pivot v.geometry κ b t τ 0 *
      (∏ i, ∑' a, Item5UntouchedRootedLabel.rootedRequestMass X J d pivot v F κ τ i (keep i) u a) *
      ∏ i, ‖A i (q.2.val i)‖ₑ
  have hrow (u : Pt) (z : ∀ i, I i) (x : P) : rows u z x ≤ products u z x := by
    have hf := packet9_testedUntouchedCountedColumns_le_rootedRequestSums X J d pivot
      ⟨π, owner, h, c, z, x⟩ u F A hκ hb.le ht τ
    unfold rows packet9UntouchedCountedColumnMass Item5UntouchedRootedColumn.row
      Item5UntouchedRootedColumn.original
    with_reducible exact hf
  have hrows : (∑' u, ∑' z, ∑' x, rows u z x) ≤ ∑' u, ∑' z, ∑' x, products u z x :=
    ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun z => ENNReal.tsum_le_tsum (hrow u z)
  have hfixed := hrows.trans hsum
  refine (mul_le_mul_right hfixed (ENNReal.ofReal O)).trans ?_
  change ENNReal.ofReal O * ((E' * ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) *
    ((∏ i, B i) * L')) ≤ _
  rw [htree, hE, hL]
  simp_rw [hB]
  rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (hgpos i).le))]
  have hcoeff := packet9_fieldTested_colorFactor_eq (r := r + 1) d first rest hw owner
    (θ := θ) ζ hb hs h₁ hΓ hζ
  dsimp only at hcoeff
  change O * E * (gram * L) * (∏ i, R i) = _ at hcoeff
  have ho : 0 ≤ O := Real.rpow_nonneg ht.le _
  have he : 0 ≤ E := by unfold E W; positivity
  have hg₀ : 0 ≤ gram := by unfold gram; positivity
  have hl : 0 ≤ L := Finset.prod_nonneg fun _ _ => by unfold a l; split <;> positivity
  have hprod : ENNReal.ofReal (O * E * (gram * L) * ∏ i, R i) =
      ENNReal.ofReal O * ENNReal.ofReal E * (ENNReal.ofReal gram * ENNReal.ofReal L) *
        ENNReal.ofReal (∏ i, R i) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ho he) (mul_nonneg hg₀ hl)),
      ENNReal.ofReal_mul (mul_nonneg ho he), ENNReal.ofReal_mul ho, ENNReal.ofReal_mul hg₀]
  rw [← hcoeff, hprod]
  change ENNReal.ofReal O * ((ENNReal.ofReal E * ENNReal.ofReal gram) *
    ((ENNReal.ofReal (∏ i, R i) * ∏ i, C i) * ENNReal.ofReal L)) ≤ _
  apply le_of_eq
  ac_rfl

section

variable {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (pivots : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M)
    (B : Fin (r + 2) → ENNReal) (hB : ∀ i, B i < ⊤)

include hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg hB

/-- Count the original untouched columns at a fixed arity and allocation.
The complete colours, relative degrees, channel histories and exterior
permutations are summed with the tested predecessor caps. -/
theorem packet9_untouched_testedColumns_le_of_coverBounds :
    let keep := fun (_ : Fin (r + 2)) (_ : List (Option ℕ)) => True
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let pivot := pivots r
    let I d i := Item5ChildAllocation (L := JetLeg) d.family (pivot d) owner i
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let U i := packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i) (X.addressRemainder J)
    let ordinary i := emptyChildLabelMass X X j F κ τ b (M * s) (keep i) (owner 0) i (c i)
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let pin := ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
      (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))
    let rows (d : JetKernelOneStepColorDatum (r + 2)) (π : Equiv.Perm (Fin d.external))
        (h : ChannelIx d.family) :=
      ∑' (u : Pt) (z : ∀ i, I d i) (x : P), ∑' w,
        packet9UntouchedCountedColumnMass X J pivots owner c A F κ b τ s t d π h u z x w
    ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    (∀ d (z : ∀ i, I d i) i, c i ∈ Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X J F τ (keep i) (owner 0) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild X J F τ (keep i) (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∑' d, ∑ π, ∑ h, O * rows d π h) ≤
      pin * (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
        (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) *
          (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, B i)) := by
  intro keep J H s pivot I P t ζ p word alloc U ordinary O pin rows
    hζ hreserve hc hOrd hTest hreg hTaylor
  let cap := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let f (d : JetKernelOneStepColorDatum (r + 2)) :=
    ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)
  let M (d : JetKernelOneStepColorDatum (r + 2)) := ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then cap i (d.degree i) l else 0
  have hrow d π h : O * rows d π h ≤ pin * (f d * M d) := by
    have hf := packet9_untouched_testedColumns_le_colorFactor X j d pivots π owner h c
      first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg hζ (hc d) hreg hTaylor
    change O * rows d π h ≤ ENNReal.ofReal
      (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ * _) * M d at hf
    have hpos : 0 ≤ item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ := by
      unfold item5InheritedColorFactor
      positivity
    rw [ENNReal.ofReal_mul hpos] at hf
    have hh : O * rows d π h ≤ (f d * pin) * M d := hf
    exact hh.trans_eq (by ac_rfl)
  have hsum := packet9_fieldInheritedColor_count_of_coverMass (r := r + 1) (by omega)
    word (congrArg (· + 1) hw) owner U A ordinary ζ hb hs h₁.le hΓ hζ hreserve B hB hOrd hTest
  refine (ENNReal.tsum_le_tsum fun d => Finset.sum_le_sum fun π _ =>
    Finset.sum_le_sum fun h _ => hrow d π h).trans ?_
  have hsplit (d : JetKernelOneStepColorDatum (r + 2)) :
      (∑ _π : Equiv.Perm (Fin d.external), ∑ _h : ChannelIx d.family, pin * (f d * M d)) =
        pin * ((∑ _π : Equiv.Perm (Fin d.external), ∑ _h : ChannelIx d.family, f d) * M d) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hsplit, ENNReal.tsum_mul_left]
  have hr : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_add_one _
  rw [hr] at hsum
  exact mul_le_mul_right hsum pin

end

/-- Count the grouped untouched columns on the original cutoff while
keeping the sourced child tests inside their respective caps. -/
theorem packet9_groupedUntouched_testedColumns_le_of_coverBounds
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge) (hw : rest.length = m)
    (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ b κWide c₁ cΓ M θ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁ cΓ M)
    (B : Fin (r + 2) → ENNReal) (hB : ∀ i, B i < ⊤) :
    let keep := fun (_ : Fin (r + 2)) (_ : List (Option ℕ)) => True
    let J := j + 1
    let H : Hist J := fun a => X.history a.val
    let s := infraredScale D.shell J
    let t := s / 2
    let ζ := 1 + KernelChart.z H
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let U i := packet9SourcedCutoffInput (D := D) H (X.source J) F τ (keep i) (X.addressRemainder J)
    let ordinary i := emptyChildLabelMass X X j F κ τ b (M * s) (keep i) (owner 0) i (c i)
    let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
    let pin := ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
      (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))
    ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 →
    (∀ i ∉ Set.range owner, c i ∈ Item5CenteredState.selection D J [] →
      (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, c i = .regular → packet9TestedPositiveCoverMass (U i)
      (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i) →
    (∀ i ∉ Set.range owner, Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X J F τ (keep i) (owner 0) i) κ b s s < ⊤) →
    (∀ i ∉ Set.range owner, D.loc = .taylor → Item5OrdinaryRow.mass
      (fun v => X.inheritedTaylorChild X J F τ (keep i) (owner 0) i (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    O * (∑' v : Item5UntouchedRootedColumn.FixedAllocationColumn X J (pivot r) owner c, ∑' u,
      packet9UntouchedGroupedColumnMass X J A pivot F κ b τ s t ⟨r, owner, c, v⟩ u) ≤
      pin * (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
        (ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * (c₁ / cΓ) ^ (r + 1) *
          (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, B i)) := by
  intro keep J H s t ζ p word alloc U ordinary O pin hz hr ho hs hg₁ hg₂
  let I (d : JetKernelOneStepColorDatum (r + 2)) i :=
    Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i
  let selected (i : Fin (r + 2)) :=
    Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (fun _ => first))
  have hsel (d : JetKernelOneStepColorDatum (r + 2)) (z : ∀ i, I d i) (i : Fin (r + 2)) :
      Item5CenteredState.selection D J ((item5AllocationSlots owner i).map (z i).2) = selected i := by
    simp only [selected, Item5CenteredState.selection, List.map_eq_nil_iff]
  by_cases hc : ∀ i, c i ∈ selected i
  · have ho' i (hi : i ∉ Set.range owner) : (∑' n, ∑ l, ordinary i n l) ≤ B i := by
      apply ho i hi
      have hnil : item5AllocationSlots owner i = [] := by
        by_contra hn
        obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil _ hn
        exact hi ⟨v.val, v.property⟩
      simpa only [selected, hnil, List.map_nil] using hc i
    have hs' i (hi : i ∈ Set.range owner) : packet9TestedPositiveCoverMass (U i)
        (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤ B i := by
      apply hs i hi
      obtain ⟨v, hv⟩ := hi
      have hn : item5AllocationSlots owner i ≠ [] :=
        List.ne_nil_of_mem (item5AllocationSlots_mem owner i ⟨v, hv⟩)
      simpa [selected, Item5CenteredState.selection, hn] using hc i
    have hc' := packet9_untouched_testedColumns_le_of_coverBounds X j pivot
      owner c first rest hw F A hb hκ hτ hRate hWide hθ hθ' h₁ hΓ hM hg B hB
      hz hr (fun d z i => (hsel d z i).symm ▸ hc i) ho' hs' hg₁ hg₂
    exact (packet9_untouchedGroupedColumnSum_eq_counted X J pivot owner c A F κ b τ s t O).trans_le hc'
  · have hzero (a : Item5UntouchedRootedColumn.FixedAllocationColumn X J (pivot r) owner c) (u : Pt) :
        packet9UntouchedGroupedColumnMass X J A pivot F κ b τ s t ⟨r, owner, c, a⟩ u = 0 := by
      obtain ⟨d, π, h, z, x, w⟩ := a
      rw [packet9_untouchedGroupedColumnMass_eq_counted]
      let v : Item5UntouchedRootedLabel d.family m (pivot r d) := ⟨π, owner, h, c, z, x⟩
      have hv : ¬ ∀ i, c i ∈ Item5CenteredState.selection D J
          ((item5AllocationSlots owner i).map (z i).2) := by
        intro hV
        exact hc fun i => hsel d z i ▸ hV i
      have hh := Item5UntouchedRootedLabel.originalColumn_row_eq_zero_of_unselectedComponent
        X J d (pivot r d) v hv F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u w
      unfold packet9UntouchedCountedColumnMass Item5UntouchedRootedColumn.row Item5UntouchedRootedColumn.original
      change (let a₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) (pivot r d)).symm v
              item5RelativeOccurrenceRow (X.unchangedWickAddresses J false) (X.unchangedWickTransport J m)
                F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u
                (a₀.originalColumn X J d w)) * _ = 0
      rw [hh, zero_mul]
    simp only [hzero, tsum_zero, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51
end
