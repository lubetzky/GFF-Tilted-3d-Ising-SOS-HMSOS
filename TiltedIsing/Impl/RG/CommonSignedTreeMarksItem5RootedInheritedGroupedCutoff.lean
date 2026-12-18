-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFixedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedCutoffEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffReindex
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchExteriorEquiv
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow

/-! # From fixed allocations to the original inherited branch cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Sum arity, ordered allocation, components and the original marked
child outside the fixed-allocation rooted columns. -/
abbrev InheritedGroupedColumn {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :=
  Σ r : ℕ, Σ owner : Fin (m + 1) → Fin (r + 2),
    Σ c : Fin (r + 2) → Item5InputComponent, Σ k : Fin (r + 2),
      InheritedFixedAllocationColumn X Y j (pivot r) owner c k

open Item5PrimitivePrefix (WickMarkKind)

/-- The rooted column carries an inherited child mark. -/
abbrev isChildColumn {D : KernelChart} {X Y : Item5PrimitivePrefix D} {j m : ℕ}
    {pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length}
    (v : Item5RootedCutoffColumn X Y j m pivot) : Prop :=
  ∃ k, v.2.2.1.2.2.2.1.2 = .inl k

/-- Group the inherited columns of the original cutoff without
identifying different source slots, component choices or marks. -/
noncomputable def inheritedGroupedEquiv {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :
    InheritedGroupedColumn X Y j m pivot ≃
      {v : Item5RootedCutoffColumn X Y j m pivot // isChildColumn v} where
  toFun := fun ⟨r, owner, c, k, d, π, h, z, x, a⟩ =>
    ⟨⟨r, d, ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩, a⟩, ⟨k, rfl⟩⟩
  invFun := fun ⟨⟨r, d, ⟨π, owner, h, ⟨c, mark⟩, z, x⟩, a⟩, hm⟩ => by
    cases mark with
    | inl k => exact ⟨r, owner, c, k, d, π, h, z, x, a⟩
    | inr k =>
      exact False.elim (by obtain ⟨_, hk⟩ := hm; cases hk)
  left_inv := by rintro ⟨r, owner, c, k, d, π, h, z, x, a⟩; rfl
  right_inv := by
    rintro ⟨⟨r, d, ⟨π, owner, h, ⟨c, mark⟩, z, x⟩, a⟩, hm⟩
    cases mark with
    | inl k => rfl
    | inr k => obtain ⟨_, hk⟩ := hm; cases hk

private theorem originalColumn_kind {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (v : Item5BranchPlacementLabel d.family m 0) (a : (childFamily X Y j d v).Ix) :
    let p := originalColumn X Y j d v a
    X.sourceWickMarkKind Y j false (p.1.atAnchor 0) p.2 = WickMarkKind.ofSum v.2.2.2.1.2 := by
  let I := Item5PrimitivePrefix.fieldMarksIx X Y j (X.addressRemainder j)
    (Y.addressRemainder j) (X.addressRemainderChange Y j)
  let kind (q : Item5RemainderSlot) (i : I q) : WickMarkKind :=
    WickMarkKind.ofSum i.1.2.2.2.2.2
  have hcast {p q : Item5RemainderSlot} (h : p = q) (i : I q) :
      kind p (Equiv.cast (congrArg I h.symm) i) = kind q i := by
    subst q
    rfl
  let p := ((parent d v).atAnchor 0).exteriorProbe D (parentPermutation d v)
  let q := v.probeSlot
  let i : I q := ⟨fieldAddress d v, a⟩
  have he : p.slot = q := parentProbe_eq d v
  have hk : kind q i = WickMarkKind.ofSum v.2.2.2.1.2 := rfl
  have htransport := hcast he i
  unfold originalColumn Item5PrimitivePrefix.sourceWickMarkKind
  change kind p.slot (Equiv.cast (congrArg I he.symm) i) = _
  exact htransport.trans hk

private theorem placed_rooted_child_iff {D : KernelChart} {X Y : Item5PrimitivePrefix D} {j m : ℕ}
    {pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length}
    (v : Item5RootedCutoffColumn X Y j m pivot) :
    let p := (Item5RootedCutoffColumn.placedEquiv X Y j m pivot v).original
    X.sourceWickMarkKind Y j false (p.1.atAnchor 0) p.2 = .child ↔ isChildColumn v := by
  rcases v with ⟨r, d, v, a⟩
  let v₀ := (rootedEquiv (u := 0) (pivot r d)).symm v
  have hk := originalColumn_kind X Y j d v₀ a
  change X.sourceWickMarkKind Y j false ((originalColumn X Y j d v₀ a).1.atAnchor 0)
    (originalColumn X Y j d v₀ a).2 = .child ↔ ∃ k, v.2.2.2.1.2 = .inl k
  rw [hk]
  change WickMarkKind.ofSum v.2.2.2.1.2 = .child ↔ _
  cases h : v.2.2.2.1.2 with
  | inl k => exact iff_of_true rfl ⟨k, rfl⟩
  | inr k =>
    refine iff_of_false ?_ (by rintro ⟨_, he⟩; cases he)
    cases k <;> simp [WickMarkKind.ofSum]

/-- A full sum of bounds over the grouped inherited columns controls
the entire original source Wick cutoff. Columns carrying line and
residual marks have zero contribution on an inherited shell. -/
theorem sourceWickBranch_env_of_groupedInherited {D : KernelChart}
    (P Q : Item5PrimitivePrefix D) (j m : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (cap : ∀ r, (Fin (m + 1) → Fin (r + 2)) → (Fin (r + 2) → Item5InputComponent) →
      Fin (r + 2) → ENNReal) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (∀ r owner c k, Env (InheritedFixedAllocationColumn.row (X := X) (Y := Y) (j := j)
      (pivot := pivot r) (owner := owner) (c := c) (k := k) F κ τ b keep) (cap r owner c k)) →
    Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
      (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t)
      (∑' r, ∑' owner, ∑' c, ∑' k, cap r owner c k) := by
  intro X Y s t w henv
  let G := InheritedGroupedColumn X Y j m pivot
  let E := inheritedGroupedEquiv X Y j m pivot
  let R := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
  let row (u : Pt) (v : G) := Item5PlacedCutoffColumn.row F w κ b s t u (R (E v).val)
  choose B hB hsum using henv
  let C (v : G) := B v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  have hC (u : Pt) (v : G) : row u v ≤ C v := by
    rcases v with ⟨r, owner, c, k, d, π, h, z, x, a⟩
    exact hB r owner c k u ⟨d, π, h, z, x, a⟩
  let M (v : Item5RootedCutoffColumn X Y j m pivot) :=
    if hv : isChildColumn v then C (E.symm ⟨v, hv⟩) else 0
  have hM (u : Pt) (v : Item5RootedCutoffColumn X Y j m pivot) :
      (if X.sourceWickMarkKind Y j false ((R v).original.1.atAnchor 0) (R v).original.2 = .child
        then Item5PlacedCutoffColumn.row F w κ b s t u (R v) else 0) ≤ M v := by
    by_cases hv : isChildColumn v
    · rw [ite_eq_left ((placed_rooted_child_iff v).mpr hv), show M v = C (E.symm ⟨v, hv⟩) from dite_eq_left hv]
      have he := hC u (E.symm ⟨v, hv⟩)
      simpa only [row, E.apply_symm_apply] using he
    · exact (ite_eq_right (fun h => hv ((placed_rooted_child_iff v).mp h))).le.trans zero_le
  have htotal : (∑' v, M v) ≤ ∑' r, ∑' owner, ∑' c, ∑' k, cap r owner c k := by
    have he (v : {v : Item5RootedCutoffColumn X Y j m pivot // isChildColumn v}) :
        M v.val = C (E.symm v) := dite_eq_left v.property
    let T : {v : Item5RootedCutoffColumn X Y j m pivot // isChildColumn v} → ENNReal := fun v => M v.val
    -- The excluded columns have zero weight, so the subtype sum is the full sum.
    have hzero (v : Item5RootedCutoffColumn X Y j m pivot) :
        (if isChildColumn v then M v else 0) = M v := by by_cases hv : isChildColumn v <;> simp [M, hv]
    have hrestrict : (∑' v, M v) = ∑' v, T v := by
      let S : Set (Item5RootedCutoffColumn X Y j m pivot) := {v | isChildColumn v}
      change (∑' v, M v) = ∑' v : S, M v.val
      rw [tsum_subtype]
      exact tsum_congr fun v => by simpa only [Set.indicator_apply, S, Set.mem_setOf_eq] using (hzero v).symm
    calc
      (∑' v, M v) = ∑' v, T v := hrestrict
      _ = ∑' v, C (E.symm v) := tsum_congr he
      _ = ∑' v, C v := E.symm.tsum_eq C
      _ ≤ _ := by
        simp only [G, InheritedGroupedColumn, ENNReal.tsum_sigma', C]
        refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun owner =>
          ENNReal.tsum_le_tsum fun c => ENNReal.tsum_le_tsum fun k => ?_
        simpa only [ENNReal.tsum_sigma'] using hsum r owner c k
  exact Item5RootedCutoffColumn.original_env_of_rooted_inheritedChild
    P Q j m birth hbirth pivot F w κ b s t _ ⟨M, hM, htotal⟩

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
