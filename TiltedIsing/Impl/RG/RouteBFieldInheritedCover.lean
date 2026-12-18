-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldGrouped
public import TiltedIsing.Impl.RG.RouteBFieldGroupedCount
public import TiltedIsing.Impl.RG.RouteBTailPeriod

import TiltedIsing.Impl.RG.RouteBFieldEngineering
import Mathlib.Order.Preorder.Finite
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchSeries
import Mathlib.Tactic

/-! # The tested inherited branch in the successor cover -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem inheritedGroupedSeries_eq
    {D : KernelChart} {m j : ℕ} {X Y : Item5PrimitivePrefix D}
    {pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length}
    (f : InheritedGroupedColumn X Y j m pivot → ENNReal) :
    (∑' v, f v) = ∑' r, ∑' (owner : Fin (m + 1) → Fin (r + 2)),
      ∑' (c : Fin (r + 2) → Item5InputComponent), ∑' (k : Fin (r + 2)),
      ∑' v : InheritedFixedAllocationColumn X Y j (pivot r) owner c k, f ⟨r, owner, c, k, v⟩ := by
  simp only [InheritedGroupedColumn, ENNReal.tsum_sigma']

/-- A grouped column tested at its original relative occurrence. -/
@[expose] noncomputable def packet9InheritedColumnMassAt
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (R : Pt → (Σ a : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (a.atAnchor 0)).Ix) → ENNReal)
    (v : InheritedGroupedColumn X Y j m pivot) (u : Pt) : ENNReal :=
  let root := (inheritedGroupedEquiv X Y j m pivot v).val
  let a := originalColumn X Y j root.2.1
    ((rootedEquiv (u := 0) (pivot root.1 root.2.1)).symm root.2.2.1) root.2.2.2
  R u a * packet9RelativeSourceTest A u a.1

/-- Specialize the tested grouped column to fixed allocation and component labels. -/
noncomputable abbrev packet9InheritedGroupedColumnMass
    {D : KernelChart} {m r : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (n : ℕ) (d : JetKernelOneStepColorDatum (n + 2)) i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (R : Pt → (Σ a : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (a.atAnchor 0)).Ix) → ENNReal)
    (v : InheritedFixedAllocationColumn X Y j (pivot r) owner c k) (u : Pt) : ENNReal :=
  packet9InheritedColumnMassAt X Y j pivot A R ⟨r, owner, c, k, v⟩ u

/-- Bound the positive degree part of an inherited Wick branch on the
original cutoff. The previous spatial scale prices the parent lines,
while the degree and label factors stay at the successor scale
(the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]). -/
theorem packet9_testedInheritedBranchCover_le_grouped
    {D : KernelChart} {m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (birth : Option ℕ) (hbirth : ∀ k, birth = some k → k < j)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i,
      Fin (d.family.words i).length)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    let X := birth.elim P (fun k => P.replaceBefore Q k)
    let Y := P.replaceBefore Q (birth.elim 0 Nat.succ)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let U := X.sourceWickAddresses Y j false
    let R := item5RelativeOccurrenceRow U (D.item5PositiveAddressTransport.wick X Y j false m)
      F W κ b s t
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U)
        A κ b t ≤
      ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
        ∑' r, ∑' (owner : Fin (m + 1) → Fin (r + 2)),
          ∑' (c : Fin (r + 2) → Item5InputComponent), ∑' (k : Fin (r + 2)),
            ∑' v, ∑' u, packet9InheritedGroupedColumnMass X Y j pivot owner c k A R v u := by
  intro X Y s t W U R
  let row (v : InheritedGroupedColumn X Y j m pivot) :=
    ∑' u, packet9InheritedColumnMassAt X Y j pivot A R v u
  have hre := inheritedGroupedSeries_eq row
  refine le_trans ?_ (mul_le_mul_right hre.le _)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  let pull := D.item5PositiveAddressTransport.wick X Y j false m
  let rows (a : ℝ) :=
    ∑' (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow U pull F W κ b a t u v * packet9RelativeSourceTest A u v.1
  have hmass : packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b t ≤
      ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) * rows t :=
    packet9_testedPositiveCoverMass_le_relativeOccurrences U pull A F κ b τ (ht.symm ▸ half_pos hs) hb
  have hshift : rows t ≤ rows s := by
    apply ENNReal.tsum_le_tsum
    intro u
    apply ENNReal.tsum_le_tsum
    intro v
    exact mul_le_mul_left (ht.symm ▸ packet9_relativeOccurrenceRow_halve_le
      U pull F W hκ hb hs u v) _
  have hcovered := hmass.trans (mul_le_mul_right (hshift.trans
    (packet9_testedInheritedBranch_le_grouped P Q j birth hbirth pivot A F κ b τ s t)) _)
  refine hcovered.trans ?_
  apply mul_le_mul_right
  refine ENNReal.tsum_le_tsum fun v => ENNReal.tsum_le_tsum fun u => ?_
  let test (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix) :=
    R u a * packet9RelativeSourceTest A u a.1
  exact (congrArg test (packet9_original_placedEquiv X Y pivot
    (inheritedGroupedEquiv X Y j m pivot v).val)).le

/-- In a full-order inherited branch the coefficient sum over owners
leaves one ordinary sibling activity. The constant is uniform in the
length of the ordered source word. -/
theorem packet9_fieldFullOrderBranchSeries_le
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (s c₁ cΓ θ δ : ℝ) (T : ENNReal)
    (hs : 0 ≤ s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hsmall : (c₁ / cΓ) * δ ≤ 1) :
    let word := first :: rest
    let C {r : ℕ} (owner : Fin word.length → Fin (r + 2)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      (2 : ℝ) ^ ((word.length : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) *
        s ^ (-(2 * θ * (p : ℝ))) * item5InheritedAllocationFactor word owner
    let w (r : ℕ) := ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * (c₁ / cΓ) ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹)
    (∑' r : ℕ, w r * (∑ k : Fin (r + 2), ∑ owner : Fin word.length → Fin (r + 2),
      (if (item5AllocationSlots owner k).length = word.length then ENNReal.ofReal (C owner) else 0) *
        (T * ENNReal.ofReal δ ^ (r + 1)))) ≤ T * ENNReal.ofReal ((c₁ / cΓ) * δ / 2) := by
  intro word C w
  have halloc (r : ℕ) (k : Fin (r + 2)) :
      (∑ owner : Fin word.length → Fin (r + 2),
        if (item5AllocationSlots owner k).length = word.length then ENNReal.ofReal (C owner) else 0) =
        ENNReal.ofReal (1 / 4 : ℝ) := by
    let g (owner : Fin word.length → Fin (r + 2)) :=
      if (item5AllocationSlots owner k).length = word.length then C owner else 0
    have hg : ∀ owner, 0 ≤ g owner := by
      intro owner
      unfold g
      split
      · unfold C item5InheritedAllocationFactor
        positivity
      · exact le_rfl
    have hsum : (∑ owner, g owner) = 1 / 4 :=
      packet9_fieldTested_fullAllocation_sum first rest k s c₁ cΓ θ
    rw [← hsum, ENNReal.ofReal_sum_of_nonneg (fun owner _ => hg owner)]
    refine Finset.sum_congr rfl fun owner _ => ?_
    by_cases h : (item5AllocationSlots owner k).length = word.length <;>
      simp only [g, h, ite_true, ite_false, ENNReal.ofReal_zero]
  have hterms (r : ℕ) :
      w r * (∑ k : Fin (r + 2), ∑ owner : Fin word.length → Fin (r + 2),
        (if (item5AllocationSlots owner k).length = word.length then ENNReal.ofReal (C owner) else 0) *
          (T * ENNReal.ofReal δ ^ (r + 1))) =
      T * (w r * (((r + 2 : ℕ) : ENNReal) *
        (ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal δ ^ (r + 1)))) := by
    simp only [← Finset.sum_mul, halloc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ac_rfl
  simp_rw [hterms]
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  have hs := sineBranch_taggedSeries_le (c₁ / cΓ) δ (1 / 4)
    (div_nonneg h₁.le hΓ.le) hδ (by norm_num) hsmall
  refine hs.trans_eq ?_
  congr 1
  ring

/-- In the full-order fibre the tested cover of the marked child
keeps the entire ordered profile list. The other children have
empty subwords and contribute their ordinary label activities. -/
theorem packet9_fullAllocation_testedCoverLabelMass_prod_eq
    {r m : ℕ} (hm : 0 < m) (owner : Fin m → Fin r) (k : Fin r)
    (hfull : (item5AllocationSlots owner k).length = m)
    (U : Fin r → SourceWord → Raw) (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) (κ b s : ℝ) :
    (∏ i, ∑' n, ∑ l, packet9AllocatedCoverLabelMass owner U A ordinary κ b s i n l) =
      packet9TestedPositiveCoverMass (U k) A κ b s *
        ∏ i ∈ Finset.univ.erase k, ∑' n, ∑ l, ordinary i n l := by
  have ho (p : Fin m) : owner p = k := by
    by_contra hi
    have hzero := allocationLength_eq_zero_of_full owner hfull hi
    have hpos := List.length_pos_of_mem (item5AllocationSlots_mem owner (owner p) ⟨p, rfl⟩)
    exact (Nat.ne_of_gt hpos) hzero
  have hmono : StrictMono (fun j : Fin m =>
      (item5AllocationSlotsEquiv owner k (Fin.cast hfull.symm j)).val) :=
    (packet9_item5AllocationSlots_strictMono owner k).comp (Fin.castOrderIso hfull.symm).strictMono
  have hslot (j : Fin (item5AllocationSlots owner k).length) :
      (item5AllocationSlotsEquiv owner k j).val = Fin.cast hfull j := by
    simpa only [Fin.cast_cast, Fin.cast_eq_self] using
      hmono.apply_eq (x := Fin.cast hfull j)
  have htest : packet9TestedPositiveCoverMass (U k)
      (fun j => A (item5AllocationSlotsEquiv owner k j).val) κ b s =
        packet9TestedPositiveCoverMass (U k) A κ b s := by
    simp_rw [hslot]
    have hcast {n : ℕ} (h : n = m) :
        packet9TestedPositiveCoverMass (U k) (fun j => A (Fin.cast h j)) κ b s =
          packet9TestedPositiveCoverMass (U k) A κ b s := by subst n; rfl
    exact hcast hfull
  have hk : k ∈ Set.range owner := ⟨⟨0, hm⟩, ho _⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), packet9_tsum_allocatedCoverLabelMass,
    ite_eq_left hk, htest, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [packet9_tsum_allocatedCoverLabelMass, ite_eq_right]
  rintro ⟨p, hp⟩
  exact (Finset.ne_of_mem_erase hi) (hp.symm.trans (ho p))

/-- Sum the full-order fibres with the actual tested child label masses.
The incoming mass is used once, and the branch coefficient pays one
ordinary sibling before the remaining arities are summed. -/
theorem packet9_fieldFullOrderCoverSeries_le
    (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (first :: rest).length → CoefficientRgEdge → ℂ)
    (F : ∀ r, (Fin (first :: rest).length → Fin (r + 2)) → Fin (r + 2) →
      Fin (r + 2) → SourceWord → Raw)
    (ordinary : ∀ r, Fin (r + 2) → Fin (r + 2) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s c₁ cΓ θ δ : ℝ) (T : ENNReal)
    (hs : 0 ≤ s) (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hδ : 0 ≤ δ) (hsmall : (c₁ / cΓ) * δ ≤ 1)
    (hsource : ∀ r owner k, (item5AllocationSlots owner k).length = (first :: rest).length →
      packet9TestedPositiveCoverMass (F r owner k k) A κ b s ≤ T)
    (hord : ∀ r k i, i ≠ k → (∑' n, ∑ l, ordinary r k i n l) ≤ ENNReal.ofReal δ) :
    let word := first :: rest
    let C {r : ℕ} (owner : Fin word.length → Fin (r + 2)) :=
      let p := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      (2 : ℝ) ^ ((word.length : ℝ) - 2) * (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) *
        s ^ (-(2 * θ * (p : ℝ))) * item5InheritedAllocationFactor word owner
    let w (r : ℕ) := ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) * (c₁ / cΓ) ^ (r + 1) *
        ((2 : ℝ) ^ (r + 2))⁻¹)
    (∑' r : ℕ, w r * (∑ k : Fin (r + 2), ∑ owner : Fin word.length → Fin (r + 2),
      (if (item5AllocationSlots owner k).length = word.length then ENNReal.ofReal (C owner) else 0) *
        ∏ i, ∑' n, ∑ l,
          packet9AllocatedCoverLabelMass owner (F r owner k) A (ordinary r k) κ b s i n l)) ≤
        T * ENNReal.ofReal ((c₁ / cΓ) * δ / 2) := by
  intro word C w
  refine le_trans ?_ (packet9_fieldFullOrderBranchSeries_le first rest s c₁ cΓ θ δ T hs h₁ hΓ hδ hsmall)
  refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right (Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun owner _ => ?_) _
  by_cases hfull : (item5AllocationSlots owner k).length = word.length
  · rw [packet9_fullAllocation_testedCoverLabelMass_prod_eq (by simp [word]) owner k hfull]
    have hprod :
        (∏ i ∈ Finset.univ.erase k, ∑' n, ∑ l, ordinary r k i n l) ≤
          ENNReal.ofReal δ ^ (r + 1) := by
      refine (Finset.prod_le_prod fun i hi => hord r k i (Finset.ne_of_mem_erase hi)).trans_eq ?_
      simp
    exact mul_le_mul_right (mul_le_mul' (hsource r owner k hfull) hprod) _
  · simp only [hfull, ite_false, zero_mul]
    exact zero_le

/-- Sum the marked predecessor activity over inherited switches at a
fixed allocation. The other children use switch-uniform activities,
so the marked child contributes its chronological cover exactly once. -/
theorem packet9_testedInheritedSwitchProducts_le
    {D : KernelChart} {m n : ℕ} (Y P : Item5PrescribedExpansion D)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) {κ b τ : ℝ}
    (hb : 0 ≤ b) (j : ℕ) (k : Fin n)
    (S : Finset (Option (Fin (j + 1)))) (B : Option (Fin (j + 1)) → Fin n → ENNReal)
    (ordinary : Fin n → ENNReal) :
    let old := P.toPrimitive
    let new := Y.toPrimitive
    let R : Option (Fin (j + 1)) → ℕ → Item5RemainderSlot → Item5AddressFamily
      | none => old.addressRemainderChange (old.replaceBefore new 0)
      | some t => (old.replaceBefore new t.val).addressRemainderChange
          (old.replaceBefore new (t.val + 1))
    let M t := packet9TestedPositiveCoverMass
      (packet9RemainderCutoffKernel D F τ (fun _ => True) (R t (j + 1)))
        A κ b (infraredScale D.shell (j + 1))
    (∀ t ∈ S, B t k ≤ M t) →
    (∀ t ∈ S, ∀ i ≠ k, B t i ≤ ordinary i) →
    (∑ t ∈ S, ∏ i, B t i) ≤ packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none *
      ∏ i ∈ Finset.univ.erase k, ordinary i := by
  intro old new R M hmarked hord
  calc
    _ ≤ ∑ t ∈ S, M t * ∏ i ∈ Finset.univ.erase k, ordinary i :=
      Finset.sum_le_sum fun t ht => by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), mul_comm]
        exact mul_le_mul' (hmarked t ht)
          (Finset.prod_le_prod fun i hi => hord t ht i (Finset.ne_of_mem_erase hi))
    _ ≤ ∑ t, M t * ∏ i ∈ Finset.univ.erase k, ordinary i :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    _ = _ := by
      rw [← Finset.sum_mul, packet9RouteBTailIncomingMass_marked_eq_sum Y P A F hb j]
      rfl

end TiltedIsing.Impl.RG.Weak51
end
