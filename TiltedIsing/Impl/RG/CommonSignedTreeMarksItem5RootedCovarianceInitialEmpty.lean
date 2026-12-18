-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInitialAddressMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow
import Mathlib.Tactic

/-! # Initial empty allocations of a covariance birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

private theorem initialCovarianceRequest_cutoffMass {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (hz : (Y.history 0).2 = 0)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2))
    (mark : Fin v.2.2.1.1.val.toList.length ⊕
      (Fin (d.pairs - v.2.2.1.1.val.toList.length) × Fin (d.pairs - v.2.2.1.1.val.toList.length)))
    (hm : v.2.2.2.1.2 = .inr mark) (hc : v.2.2.2.1.1 i = .regular)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (u : Pt) :
    let S := rootedChildSlot d pivot v i u
    (rootedRequestFamily X Y 0 d pivot v u i).cutoffMass F w =
      if d.mask i S.legs then (Y.addressRemainder 0 S).cutoffMass F w else 0 := by
  intro S
  let H : Hist 0 := fun k => Y.history k.val
  have hH : KernelChart.z H = 0 := hz
  have hL : rootedSiblingLocal D H (Y.source 0) d pivot v i u = 0 := by
    unfold rootedSiblingLocal
    rw [hc]
    exact item5_localChild_zero D H hH _ _ _ _ _ _
  have hζ : rootedSiblingFactor H d pivot v i u = if d.mask i S.legs then 1 else 0 := by
    simp only [rootedSiblingFactor, hc, true_and, hH, add_zero, inv_one, one_pow, S]
  have hv := rootedRequest_eq_covariance X Y 0 d pivot v u i mark hm
  dsimp only at hv
  unfold rootedRequestFamily
  rw [hv, hL, hζ]
  simp only [ne_eq, not_true_eq_false, false_and, ite_false]
  rw [addressList, Item5AddressFamily.cutoffMass_bind]
  change (∑ k : Fin 2, (addressFamily (X.addressRemainder 0) (Y.addressRemainder 0)
    (X.addressRemainderChange Y 0) none
    ((siblingRequests true S 0 (if d.mask i S.legs then 1 else 0)).get k)).cutoffMass F w) = _
  rw [Fin.sum_univ_two]
  change (Item5AddressFamily.single 0).cutoffMass F w +
    ((Y.addressRemainder 0 S).scale (if d.mask i S.legs then 1 else 0)).cutoffMass F w = _
  have hzero : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  rw [hzero, zero_add, Item5AddressFamily.cutoffMass_scale]
  by_cases h : d.mask i S.legs <;> simp [h]

/-- The initial ordinary complete-label array retains the paid internal
tree and the initial ordinary endpoint tag. -/
@[expose] noncomputable def initialCovarianceEmptySlice {D : KernelChart}
    (Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (κ b τ : ℝ)
    (keep : List (Option ℕ) → Prop) (n : ℕ) (l : Fin (n + 2) → JetLeg) : ENNReal :=
  let s := infraredScale D.shell 0
  ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2)) *
    Item5OrdinaryRow.slice (fun p => (Y.addressRemainder 0 p.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)) κ s l

/-- Sum the shell-zero ordinary color array using the same cutoff and
pay the stored internal tree from the wider endpoint norm. -/
theorem initialCovarianceEmptySlice_tsum_le {D : KernelChart}
    (Y : Item5PrimitivePrefix D) (F : Item5Cutoff) {κ κWide b τ : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide) :
    (∑' n, ∑ l, initialCovarianceEmptySlice Y F κ b τ keep n l) ≤
      if keep [none] then wickJoinedNormAt Y.ordinary κWide b (infraredScale D.shell 0) else 0 := by
  let s := infraredScale D.shell 0
  let A (p : Item5OrdinaryRow) := (Y.addressRemainder 0 p.slot).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine le_trans ?_ (Y.addressRemainder_zero_ordinary_mass_le F keep hτ hwide)
  rw [Item5OrdinaryRow.mass_eq_tsum_slices]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true, zero_add, Nat.succ_ne_zero, ite_false]
  apply le_of_eq
  apply tsum_congr
  intro n
  rw [tsum_fintype, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  let v := b ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)
  change ENNReal.ofReal (v / (n + 2).factorial) * Item5OrdinaryRow.slice A κ s l =
    ENNReal.ofReal v * ((n + 2).factorial : ENNReal)⁻¹ * Item5OrdinaryRow.slice A κ s l
  have hv : 0 ≤ v := by unfold v; positivity
  have hd : 0 < ((n + 2).factorial : ℝ) := by positivity
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hv, ENNReal.ofReal_inv_of_pos hd, ENNReal.ofReal_natCast]

/-- On shell zero an empty allocation of either covariance birth uses
only the new initial ordinary endpoint. Its per-occurrence envelope
is uniform over the restored anchor, with one complete-label slice
for each color. -/
theorem rootedRequestMass_zero_emptyCovariance_env_and_colorSum
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (hz : (Y.history 0).2 = 0)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i = .regular) (F : Item5Cutoff) (κ b τ : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) :
    let a := d.family
    let Z k := Item5ChildAllocation (L := JetLeg) a pivot owner k
    let s := infraredScale D.shell 0
    let g := sineBranchDegreeWeight b s (a.words i).length
    ∃ U : Z i → ENNReal,
      (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        initialCovarianceEmptySlice Y F κ b τ keep (d.degree i) l else 0) ∧
      ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
        (mark : Fin h.1.val.toList.length ⊕
          (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
        let α k := (jetKernelOneStepRelativeOccurrence a pivot (fun k => (z k).1) k).1
        let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        Env (fun u p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p) (U (z i)) := by
  intro a Z s g
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let I := {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}
  let M (y : I) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    if d.mask i l then ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (Y.addressRemainder 0 ⟨[], (a.words i).length, l, x⟩).cutoffMass F w else 0
  let U (z : Z i) := ENNReal.ofReal g * M z.1
  refine ⟨U, ?_, ?_⟩
  · have hinj : Function.Injective (fun z : Z i => (z.1 : I)) := by
      intro z z' he
      apply Prod.ext he
      funext k
      have hempty := item5AllocationSlots_mem owner i k
      rw [hi] at hempty
      exact False.elim (List.not_mem_nil hempty)
    rw [show (∑' z, U z) = ENNReal.ofReal g * ∑' z : Z i, M z.1 from ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective hinj M) _).trans ?_
    -- Introduce the degree equality once, outside the dependent branch carrier.
    let mass (n : ℕ) (p : Fin (n + 1)) (mask : (Fin (n + 1) → JetLeg) → Prop) :=
      ∑' y : {y : Fin (n + 1) → JetLeg × Pt // (y p).2 = 0},
        if mask (Prod.fst ∘ y.val) then ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
          (Y.addressRemainder 0 ⟨[], n + 1, Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0
    have hslice n (p : Fin (n + 1)) (mask : (Fin (n + 1) → JetLeg) → Prop) :
        mass n p mask = ∑ l, if mask l then Item5OrdinaryRow.slice
          (fun v => (Y.addressRemainder 0 v.slot).cutoffMass F w) κ s l else 0 := by
      let J := {y : Fin (n + 1) → JetLeg × Pt // (y p).2 = 0}
      let f (l : Fin (n + 1) → JetLeg) (y : J) :=
        if l = Prod.fst ∘ y.val then
          if mask l then ENNReal.ofReal (s ^ jetWordOrder l *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            (Y.addressRemainder 0 ⟨[], n + 1, l, Prod.snd ∘ y.val⟩).cutoffMass F w else 0
        else 0
      have hf (l : Fin (n + 1) → JetLeg) :
          (∑' y, f l y) = if mask l then Item5OrdinaryRow.slice
            (fun v => (Y.addressRemainder 0 v.slot).cutoffMass F w) κ s l else 0 := by
        have h := Y.addressRemainder_ordinary_pinned_slice 0 F τ keep κ s p l mask
        dsimp only at h
        rw [← h]
        apply tsum_congr
        intro y
        have he : ((fun j => (y.val j).1) = l) ↔ l = Prod.fst ∘ y.val := eq_comm
        simp only [f, he, ite_and]
        rfl
      simp_rw [← hf]
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      apply tsum_congr
      intro y
      change _ = ∑ l, f l y
      simp only [f, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hchange {n n' : ℕ} (hh : n = n') (p : Fin n) (mask : (Fin n → JetLeg) → Prop) :
        (∑' y : {y : Fin n → JetLeg × Pt // (y p).2 = 0},
          if mask (Prod.fst ∘ y.val) then ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            (Y.addressRemainder 0 ⟨[], n, Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0) =
        (∑' y : {y : Fin n' → JetLeg × Pt // (y (Fin.cast hh p)).2 = 0},
          if mask (Prod.fst ∘ y.val ∘ Fin.cast hh) then ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            (Y.addressRemainder 0 ⟨[], n', Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0) := by
      subst n'
      rfl
    have hm : (∑' y, M y) = mass (d.degree i + 1) (Fin.cast (d.length i) (pivot i))
        (jetKernelOneStepWordColorMask (d.color i)) := by
      rw [show (∑' y, M y) = _ from hchange (d.length i) (pivot i) (d.mask i)]
      apply tsum_congr
      intro y
      have hmask (l : Fin (d.degree i + 2) → JetLeg) :
          d.mask i (l ∘ Fin.cast (d.length i)) ↔ jetKernelOneStepWordColorMask (d.color i) l := by
        constructor
        · intro h j
          simpa only [JetKernelOneStepColorDatum.mask, Function.comp_apply, Fin.cast_cast,
            Fin.cast_eq_self] using h (Fin.cast (d.length i).symm j)
        · exact fun h j => h (Fin.cast (d.length i) j)
      exact if_congr (hmask (Prod.fst ∘ y.val)) rfl rfl
    rw [hm, hslice, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    have hg : g = sineBranchDegreeWeight b s (d.degree i + 2) := congrArg (sineBranchDegreeWeight b s) (d.length i)
    simp only [initialCovarianceEmptySlice, hg, mul_ite, mul_zero]
    exact le_rfl
  · intro π h z x mark α v e
    refine ⟨fun p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep 0 p, ?_, ?_⟩
    · intro u p
      exact (congrArg (e * ·) (rootedRequestMass_emptyCovariance_eq_zeroAnchor X Y 0 d pivot
        v i mark rfl hi F κ τ keep u p)).le
    · let S := rootedChildSlot d pivot v i 0
      let shift := item5BranchAbsolutePivot 0 z x i
      let l := Prod.fst ∘ (z i).1.val
      let y := Prod.snd ∘ (z i).1.val
      let Q : Item5RemainderSlot := ⟨[], (a.words i).length, l, y⟩
      have hS : S = Q.translateSources shift := by
        unfold S rootedChildSlot item5RootedBranchChildRequest
        simp only [v, hi, List.map_nil, Q, shift, l, y]
        rfl
      have hcov := item5_rootedBranch_childCover_eq a pivot owner 0 z x i s
      have hcover : wickSpatialLength (wickSpatialSites s S.endpointPositions) =
          wickSpatialLength (wickSpatialSites s y) := by
        rw [hS]
        change wickSpatialLength (wickSpatialSites s
          (⟨[], (a.words i).length, l, fun k => y k + shift⟩ : Item5RemainderSlot).endpointPositions) = _
        rw [Item5RemainderSlot.endpointPositions_nil]
        exact wickSpatialLength_sites_translate s y shift
      have hmass : (Y.addressRemainder 0 S).cutoffMass F w =
          (Y.addressRemainder 0 Q).cutoffMass F w := by
        rw [hS]
        exact Y.addressRemainder_ordinary_recenter 0 F τ keep l y shift
      have hlegs : α ∘ (a.words i).get = l := relativeOccurrence_childLegs a pivot owner z i
      have hsum := rootedRequestMass_tsum_eq_cutoffMass X Y 0 d pivot v F κ τ i keep 0
      rw [ENNReal.tsum_mul_left, hsum]
      dsimp only [v, item5BranchAddressAt]
      dsimp only at hcov
      rw [hcov, hcover]
      have hreq := initialCovarianceRequest_cutoffMass X Y hz d pivot v i mark rfl hc F w 0
      rw [hreq, hmass]
      change e * (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) *
        (if d.mask i l then (Y.addressRemainder 0 Q).cutoffMass F w else 0)) ≤ U (z i)
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      have hg : 0 ≤ g := by unfold g sineBranchDegreeWeight; positivity
      have hE : e = ENNReal.ofReal g * ENNReal.ofReal (s ^ jetWordOrder l) := by
        unfold e
        rw [hlegs, ENNReal.ofReal_mul hg]
      rw [hE]
      change _ ≤ ENNReal.ofReal g * (if d.mask i l then ENNReal.ofReal
        (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) *
        (Y.addressRemainder 0 Q).cutoffMass F w else 0)
      rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
      by_cases hm : d.mask i l <;> simp only [hm, ite_true, ite_false, mul_zero] <;>
        exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
