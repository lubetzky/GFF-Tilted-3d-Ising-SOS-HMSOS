-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldCountedColumns
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedCovarianceZero
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent
import all TiltedIsing.Impl.RG.RouteBSuccessorCarry
import Mathlib.Tactic

/-! # Ordered testing of the positive-field Wick cutoff -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Restore the absolute test on a relative coefficient query. The
query uses the original source order even when edges coincide. -/
noncomputable def packet9RelativeSourceTest {m : ℕ}
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (u : Pt)
    (r : Item5RelativeSourceSlot m) : ENNReal :=
  ∏ i, ‖A i ((item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1).2.val i)‖ₑ

/-- The tested positive cutoff mass is bounded by the positive occurrence
sum. The output engineering power converts the occurrence weight to
the field-mass units. -/
theorem packet9_testedPositiveCoverMass_le_relativeOccurrences
    {D : KernelChart} {m : ℕ} (U : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m), (U (r.atAnchor 0)).Ix ≃ (U (r.atAnchor u)).Ix)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b t ≤
      ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
        ∑' (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
          item5RelativeOccurrenceRow U pull F W κ b t t u a *
            packet9RelativeSourceTest A u a.1 := by
  intro W
  let K := packet9RemainderCutoffKernel D F τ (fun _ => True) U
  let O := ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ)))
  let mass (n : ℕ) (e : Fin (m + 1) → CoefficientRgEdge)
      (l : Fin n → JetLeg) (x : Fin n → Pt) :=
    ENNReal.ofReal (‖K (List.ofFn e) n l x‖ *
      (b ^ n / n.factorial) * t ^ ((n : ℝ) / 2) * t ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites t (Fin.append x (anchor ∘ e)))) *
      ∏ i, ‖A i (e i)‖)
  let M (n : ℕ) := ∑' e, ∑' l, ∑' x, mass (n + 2) e l x
  have hcover : packet9TestedPositiveCoverMass K A κ b t ≤ ∑' n, M n := by
    change (∑' q, M (2 * q)) ≤ _
    exact ENNReal.tsum_comp_le_tsum_of_injective (by intro x y h; omega) _
  refine hcover.trans ?_
  have hpin (n : ℕ) :
      M n = ∑' (u : Pt) (e : Item5PinnedSources m u) (l : Fin (n + 2) → JetLeg)
        (x : Fin (n + 2) → Pt), mass (n + 2) e.val l x := by
    unfold M
    exact (ENNReal.tsum_fiberwise _ (fun e : Fin (m + 1) → CoefficientRgEdge => anchor (e 0))).symm
  simp_rw [hpin]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_sigma']
  simp_rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun n => ?_
  let E := Equiv.prodCongr (item5TranslateSourcePlacement (n + 2) m 0 u)
    (Equiv.refl (Fin (n + 2) → JetLeg))
  let g (z : Item5SourcePlacement (n + 2) m u × (Fin (n + 2) → JetLeg)) :=
    mass (n + 2) z.1.2.val z.2 z.1.1
  have hre : (∑' (e : Item5PinnedSources m u) (l : Fin (n + 2) → JetLeg)
        (x : Fin (n + 2) → Pt), mass (n + 2) e.val l x) = ∑' z, g (E z) := by
    rw [E.tsum_eq g, ENNReal.tsum_prod' (f := g)]
    rw [ENNReal.tsum_prod (f := fun x e => ∑' l, g ((x, e), l))]
    rw [ENNReal.tsum_comm (α := (Fin (n + 2) → Pt))]
    exact tsum_congr fun e => ENNReal.tsum_comm
  rw [hre]
  refine ENNReal.tsum_le_tsum fun z => ?_
  let r : Item5RelativeSourceSlot m := ⟨n, z⟩
  let B := U (r.atAnchor u)
  let coeff (i : B.Ix) := ‖B.coefficient i‖ₑ *
    W (B.ordinaryEndpoints i) (B.wickLinks i) (B.endpointLinks i)
  have hmass :
      g (E z) = O * (r.weight κ b t t u * (B.cutoffMass F W) *
        packet9RelativeSourceTest A u r) := by
    let p := (E z).1
    have hK := packet9RemainderCutoffKernel_enorm D F τ (fun _ => True) U (r.atAnchor u)
    have hpower : t ^ (2 - ((m + 1 : ℕ) : ℝ)) *
        t ^ (-engineeringDimension (n + 2) (m + 1)) = t ^ (((n + 2 : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add ht]
      congr 1
      unfold engineeringDimension
      ring
    change ENNReal.ofReal (‖K (r.atAnchor u).word (n + 2) z.2 p.1‖ *
      (b ^ (n + 2) / (n + 2).factorial) * t ^ (((n + 2 : ℕ) : ℝ) / 2) *
      t ^ jetWordOrder z.2 * Real.exp (κ * wickSpatialLength
        (wickSpatialSites t (Fin.append p.1 (anchor ∘ p.2.val)))) * ∏ i, ‖A i (p.2.val i)‖) = _
    rw [← hpower]
    have hprod : (∏ i, ‖A i (p.2.val i)‖ₑ) = ENNReal.ofReal (∏ i, ‖A i (p.2.val i)‖) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [show packet9RelativeSourceTest A u r = _ from hprod]
    unfold O Item5RelativeSourceSlot.weight
    change _ = ENNReal.ofReal _ * (ENNReal.ofReal _ * B.cutoffMass F W * _)
    rw [← hK, ← ofReal_norm]
    let a := b ^ (n + 2) / (n + 2).factorial *
      t ^ (-engineeringDimension (n + 2) (m + 1)) * t ^ jetWordOrder z.2 *
      Real.exp (κ * wickSpatialLength (wickSpatialSites t (Fin.append p.1 (anchor ∘ p.2.val))))
    let c := ‖K (r.atAnchor u).word (n + 2) z.2 p.1‖
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hc : 0 ≤ c := norm_nonneg _
    change _ = ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
      (ENNReal.ofReal a * ENNReal.ofReal c * ENNReal.ofReal (∏ i, ‖A i (p.2.val i)‖))
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hc),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
    congr 1
    dsimp [a, c]
    ring
  rw [hmass, ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  rw [Item5AddressFamily.cutoffMass, Finset.mul_sum, Finset.sum_mul]
  let f (i : B.Ix) := if i ∈ B.select F then
    r.weight κ b t t u * coeff i * packet9RelativeSourceTest A u r else 0
  calc
    _ = ∑ i ∈ B.select F, f i := by
      exact Finset.sum_congr rfl fun i hi => (ite_eq_left hi).symm
    _ ≤ ∑' i, f i := ENNReal.sum_le_tsum _
    _ = _ := by
      rw [← (pull u r).tsum_eq f]
      refine tsum_congr fun i => ?_
      change f (pull u r i) =
        item5RelativeOccurrenceRow U pull F W κ b t t u ⟨r, i⟩ * packet9RelativeSourceTest A u r
      unfold f item5RelativeOccurrenceRow
      by_cases hi : (pull u r) i ∈ B.select F
      · rw [ite_eq_left hi, ite_eq_left hi]
      · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]

open Item5BranchPlacementLabel

/-- The test on the relative parent is the product on the absolute
ordered sources of the rooted placement. -/
theorem packet9_relativeSourceTest_originalColumn
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt)
    (w : (childFamily X Y j d ((rootedEquiv (u := 0) pivot).symm v)).Ix) :
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    packet9RelativeSourceTest A u
      (originalColumn X Y j d ((rootedEquiv (u := 0) pivot).symm v) w).1 =
      ∏ i, ‖A i (p.2.val i)‖ₑ := by
  intro p
  have hs := (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1
    v.2.2.2.2.1 v.2.2.2.2.2 u).2
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  change item5SourceAt
    (anchor (((item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2).2.val i) +
      (u - 0))
    (((item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2).2.val i).2 =
    p.2.val i
  rw [sub_zero]
  exact (hs i).symm

/-- Sum all inherited positive branching columns with the tests in the
fibre, retaining the absolute anchor while grouping by allocation. -/
theorem packet9_testedInheritedBranch_le_grouped
    {D : KernelChart} {m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (birth : Option ℕ) (hbirth : ∀ k, birth = some k → k < j)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i,
      Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ s t : ℝ) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let U := X.sourceWickAddresses Y j false
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let R := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    let E := inheritedGroupedEquiv X Y j m pivot
    let test (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix) :=
      packet9RelativeSourceTest A u a.1
    (∑' (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow U (D.item5PositiveAddressTransport.wick X Y j false m)
        F W κ b s t u a * test u a) ≤
      ∑' (v : InheritedGroupedColumn X Y j m pivot) (u : Pt),
        Item5PlacedCutoffColumn.row F W κ b s t u (R (E v).val) * test u (R (E v).val).original := by
  intro X Y U W R E test
  let row := item5RelativeOccurrenceRow U (D.item5PositiveAddressTransport.wick X Y j false m)
    F W κ b s t
  let child (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix) :=
    X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child
  obtain ⟨hh, hΓ, hg⟩ := P.inheritedCursors_current Q j birth hbirth
  have hzero (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix)
      (ha : ¬ child a) : row u a = 0 := by
    rcases a with ⟨r, π, v⟩
    cases hv : v.1.2.2.2.2.2 with
    | inl k => exact (ha (congrArg Item5PrimitivePrefix.WickMarkKind.ofSum hv)).elim
    | inr k =>
      exact X.relativeWickBranchOccurrenceRow_eq_zero_of_covariance_of_current Y j m r π
        hh hΓ (congrArg JetKernelOneStepPairingData.value hg) v ⟨k, hv⟩ u F W κ b s t
  rw [ENNReal.tsum_comm (α := InheritedGroupedColumn X Y j m pivot)]
  refine ENNReal.tsum_le_tsum fun u => ?_
  let col (v : {v : Item5RootedCutoffColumn X Y j m pivot // isChildColumn v}) :=
    Item5PlacedCutoffColumn.row F W κ b s t u (R v.val) * test u (R v.val).original
  rw [E.tsum_eq col, ← ENNReal.tsum_fiberwise col (fun v => (R v.val).original)]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : child a
  · have hf (v : {v : Item5RootedCutoffColumn X Y j m pivot // (R v).original = a}) :
        isChildColumn v.val := (placed_rooted_child_iff v.val).mp (v.property.symm ▸ ha)
    let e : {v : Item5RootedCutoffColumn X Y j m pivot // (R v).original = a} ≃
        {v : {v : Item5RootedCutoffColumn X Y j m pivot // isChildColumn v} //
          (R v.val).original = a} :=
      ⟨fun v => ⟨⟨v.val, hf v⟩, v.property⟩, fun v => ⟨v.val.val, v.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    calc
      _ ≤ (∑' v : {v : Item5RootedCutoffColumn X Y j m pivot // (R v).original = a},
          Item5PlacedCutoffColumn.row F W κ b s t u (R v.val)) * test u a :=
        mul_le_mul_left (Item5RootedCutoffColumn.original_row_le_rooted_fibre
          X Y j m pivot F W κ b s t u a) _
      _ = _ := by
        change _ = ∑' v : {v : {v : Item5RootedCutoffColumn X Y j m pivot // isChildColumn v} //
          (R v.val).original = a}, col v.val
        rw [← e.tsum_eq (fun v => col v.val), ← ENNReal.tsum_mul_right]
        refine tsum_congr fun v => ?_
        change _ = Item5PlacedCutoffColumn.row F W κ b s t u (R v.val) * test u (R v.val).original
        rw [v.property]
  · rw [show item5RelativeOccurrenceRow U _ F W κ b s t u a = 0 from hzero u a ha, zero_mul]
    exact zero_le

/-- The relative Wick weight can charge the earlier spatial scale while
keeping the successor field and jet factors. -/
theorem packet9_relativeOccurrenceRow_halve_le {m : ℕ}
    (U : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m), (U (r.atAnchor 0)).Ix ≃ (U (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (W : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix) :
    item5RelativeOccurrenceRow U pull F W κ b (s / 2) (s / 2) u v ≤
      item5RelativeOccurrenceRow U pull F W κ b s (s / 2) u v := by
  let t := s / 2
  let p := item5TranslateSourcePlacement (v.1.1 + 2) m 0 u v.1.2.1
  let x := Fin.append p.1 (anchor ∘ p.2.val)
  let factor := b ^ (v.1.1 + 2) / (v.1.1 + 2).factorial *
    t ^ (-engineeringDimension (v.1.1 + 2) (m + 1)) * t ^ jetWordOrder v.1.2.2
  have hf : 0 ≤ factor := by
    have ht : 0 < t := half_pos hs
    dsimp [factor]
    positivity
  have hw : v.1.weight κ b t t u ≤ v.1.weight κ b s t u := by
    apply ENNReal.ofReal_le_ofReal
    change factor * Real.exp (κ * wickSpatialLength (wickSpatialSites t x)) ≤
      factor * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs x) hκ)) hf
  unfold item5RelativeOccurrenceRow
  dsimp only
  by_cases hv : pull u v.1 v.2 ∈ (U (v.1.atAnchor u)).select F
  · rw [ite_eq_left hv, ite_eq_left hv]
    exact mul_le_mul_left hw _
  · rw [ite_eq_right hv, ite_eq_right hv]

/-- Split the tested marked Wick mass by the original unary and
branching selections. Both summands use the successor scale. -/
theorem packet9_testedMarkedWick_eq_unary_add_branch {D : KernelChart} {m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (κ b τ : ℝ) :
    let t := infraredScale D.shell (j + 1)
    let K := packet9RemainderCutoffKernel D F τ (fun _ => True)
    packet9TestedPositiveCoverMass (K (fun v => X.addressFieldMarks Y j v
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j))) A κ b t =
      packet9TestedPositiveCoverMass (K (X.sourceWickAddresses Y j true)) A κ b t +
        packet9TestedPositiveCoverMass (K (X.sourceWickAddresses Y j false)) A κ b t := by
  classical
  intro t K
  apply testedCoverMass_eq_add
  intro q e l x
  simp only [Item5PrimitivePrefix.addressFieldMarks, Item5PrimitivePrefix.sourceWickAddresses,
    Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_add]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => decide (i.1.siblings = 0) = true)]
  simp only [Bool.not_eq_true]

end TiltedIsing.Impl.RG.Weak51
end
