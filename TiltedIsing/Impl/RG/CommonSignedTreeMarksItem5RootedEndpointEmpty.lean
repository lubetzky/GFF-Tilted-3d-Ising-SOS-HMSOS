-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryInitialAddressMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFixedAllocation

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow
import Mathlib.Tactic

/-! # Ordinary children of the initial endpoint comparison -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest
open Item5CenteredAddress (unaryInheritedRequests)

/-- The endpoint change at the selected occurrence, and the untouched
chronological side at every other child. -/
@[expose] noncomputable def initialEndpointChild {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (k i : Fin r) : Item5RemainderSlot → Item5AddressFamily :=
  if i = k then X.addressRemainderChange Y 0
  else (if i < k then Y else X).addressRemainder 0

/-- Complete ordinary endpoint slices on the original child cutoff. -/
@[expose] noncomputable def initialEndpointEmptySlice {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (k i : Fin r) (F : Item5Cutoff) (κ τ b : ℝ)
    (keep : List (Option ℕ) → Prop) (n : ℕ) (l : Fin (n + 2) → JetLeg) : ENNReal :=
  let s := infraredScale D.shell 0
  ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2)) *
    Item5OrdinaryRow.slice (fun p => (initialEndpointChild X Y k i p.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)) κ s l

/-- The empty selected child uses a difference and carries no ordinary
endpoint tag. An untouched empty child keeps the tag of its own side. -/
theorem initialEndpointEmptySlice_tsum_le {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (k i : Fin r) (F : Item5Cutoff) {κ κWide b τ : ℝ}
    (hb : 0 ≤ b) (keep : List (Option ℕ) → Prop) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide) :
    let s := infraredScale D.shell 0
    (∑' n, ∑ l, initialEndpointEmptySlice X Y k i F κ τ b keep n l) ≤
      if i = k then
        (if keep [] then wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s else 0)
      else if keep [none] then wickJoinedNormAt (if i < k then Y else X).ordinary κWide b s else 0 := by
  intro s
  let A (p : Item5OrdinaryRow) := (initialEndpointChild X Y k i p.slot).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine le_trans (b := Item5OrdinaryRow.mass A κ b s s) ?_ ?_
  · rw [Item5OrdinaryRow.mass_eq_tsum_slices]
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
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hv, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  · by_cases h : i = k
    · simpa only [A, initialEndpointChild, h, ite_true] using
        X.addressRemainderChange_zero_ordinary_mass_le Y F keep hτ hwide (b := b)
    · simpa only [A, initialEndpointChild, h, ite_false] using
        (if i < k then Y else X).addressRemainder_zero_ordinary_mass_le F keep hτ hwide (b := b)

private theorem initialEndpointRequest_cutoffMass {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (hh : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0)
    (hz : (X.history 0).2 = 0) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hc : v.2.2.2.1.1 i = .regular)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (u : Pt) :
    let S := rootedChildSlot d pivot v i u
    (rootedRequestFamily X Y 0 d pivot v u i).cutoffMass F w =
      if d.mask i S.legs then (initialEndpointChild X Y k i S).cutoffMass F w else 0 := by
  intro S
  let H : Hist 0 := fun k => X.history k.val
  let A := X.addressRemainder 0
  let B := Y.addressRemainder 0
  let C := X.addressRemainderChange Y 0
  let R := if d.mask i S.legs then (1 : ℂ) else 0
  have hH : KernelChart.z H = 0 := hz
  have hL : rootedSiblingLocal D H (X.source 0) d pivot v i u = 0 := by
    unfold rootedSiblingLocal
    rw [hc]
    exact item5_localChild_zero D H hH _ _ _ _ _ _
  have hζ : rootedSiblingFactor H d pivot v i u = R := by
    simp only [rootedSiblingFactor, hc, true_and, hH, add_zero, inv_one, one_pow, S, R]
  have hzero : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
  by_cases hi : i = k
  · subst i
    have ht := rootedRequest_eq_inheritedMarked_of_current X Y 0 d pivot v u k hk hh hΓ
    change rootedRequest X Y 0 d pivot v u k = (none,
      unaryInheritedRequests S (rootedSiblingFactor H d pivot v k u)) at ht
    unfold rootedRequestFamily
    rw [ht, hζ, addressList, Item5AddressFamily.cutoffMass_bind]
    let L (i : Fin 3) := addressFamily A B C none ((unaryInheritedRequests S R).get i)
    change (∑ i : Fin 3, (L i).cutoffMass F w) = _
    have h₀ : L 0 = Item5AddressFamily.single 0 := rfl
    have h₁ : L 1 = (A S).scale 0 := rfl
    have h₂ : L 2 = (C S).scale R := rfl
    rw [Fin.sum_univ_three, h₀, h₁, h₂, hzero]
    simp only [Item5AddressFamily.cutoffMass_scale, enorm_zero, zero_mul, zero_add,
      initialEndpointChild, ite_true]
    unfold R C
    split_ifs <;> simp
  · have ht := rootedRequest_eq_inheritedSibling_of_current X Y 0 d pivot v u k i hk hi hh hΓ
    change rootedRequest X Y 0 d pivot v u i =
      (if (0 : ℕ) ≠ 0 ∧ S.word = [] then some 0 else none,
        siblingRequests (decide (i < k)) S (rootedSiblingLocal D H (X.source 0) d pivot v i u)
          (rootedSiblingFactor H d pivot v i u)) at ht
    unfold rootedRequestFamily
    rw [ht, hL, hζ]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false,
      addressList, Item5AddressFamily.cutoffMass_bind, initialEndpointChild, hi]
    let L (j : Fin 2) := addressFamily A B C none ((siblingRequests (decide (i < k)) S 0 R).get j)
    change (∑ j : Fin 2, (L j).cutoffMass F w) =
      if d.mask i S.legs then ((if i < k then Y else X).addressRemainder 0 S).cutoffMass F w else 0
    have h₀ : L 0 = Item5AddressFamily.single 0 := rfl
    rw [Fin.sum_univ_two, h₀, hzero, zero_add]
    let read (side : Bool) (j : Fin 2) :=
      addressFamily A B C none ((siblingRequests side S 0 R).get j)
    have hread : L 1 = read (decide (i < k)) 1 := rfl
    by_cases hlt : i < k
    · have h₁ : L 1 = (B S).scale R :=
        hread.trans (congrArg (fun side => read side 1) (decide_eq_true hlt))
      rw [h₁, Item5AddressFamily.cutoffMass_scale, ite_eq_left hlt]
      unfold R B
      split_ifs <;> simp
    · have h₁ : L 1 = (A S).scale R :=
        hread.trans (congrArg (fun side => read side 1) (decide_eq_false hlt))
      rw [h₁, Item5AddressFamily.cutoffMass_scale, ite_eq_right hlt]
      unfold R A
      split_ifs <;> simp

/-- At an empty allocation, the selected endpoint and both sibling sides
use their own paid ordinary slice. The same slice bounds each restored
anchor on the original cutoff. -/
theorem rootedRequestMass_zero_emptyEndpoint_env_and_colorSum
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (hh : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0)
    (hz : (X.history 0).2 = 0)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2))
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i = .regular) (F : Item5Cutoff) (κ b τ : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) :
    let a := d.family
    let Z k := Item5ChildAllocation (L := JetLeg) a pivot owner k
    let s := infraredScale D.shell 0
    let g := sineBranchDegreeWeight b s (a.words i).length
    ∃ U : Z i → ENNReal,
      (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        initialEndpointEmptySlice X Y k i F κ τ b keep (d.degree i) l else 0) ∧
      ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let α k := (jetKernelOneStepRelativeOccurrence a pivot (fun k => (z k).1) k).1
        let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        Env (fun u p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p) (U (z i)) := by
  intro a Z s g
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let A := initialEndpointChild X Y k i
  have hA {n : ℕ} (l : Fin n → JetLeg) (y : Fin n → Pt) (t : Pt) :
      (A ⟨[], n, l, fun j => y j + t⟩).cutoffMass F w = (A ⟨[], n, l, y⟩).cutoffMass F w := by
    by_cases h : i = k
    · simpa only [A, initialEndpointChild, h, ite_true] using
        X.addressRemainderChange_ordinary_recenter Y 0 F τ keep l y t
    · simpa only [A, initialEndpointChild, h, ite_false] using
        (if i < k then Y else X).addressRemainder_ordinary_recenter 0 F τ keep l y t
  let I := {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}
  let M (y : I) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    if d.mask i l then ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (initialEndpointChild X Y k i ⟨[], (a.words i).length, l, x⟩).cutoffMass F w else 0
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
          (initialEndpointChild X Y k i ⟨[], n + 1, Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0
    have hslice n (p : Fin (n + 1)) (mask : (Fin (n + 1) → JetLeg) → Prop) :
        mass n p mask = ∑ l, if mask l then Item5OrdinaryRow.slice
          (fun v => (initialEndpointChild X Y k i v.slot).cutoffMass F w) κ s l else 0 := by
      let J := {y : Fin (n + 1) → JetLeg × Pt // (y p).2 = 0}
      let f (l : Fin (n + 1) → JetLeg) (y : J) :=
        if l = Prod.fst ∘ y.val then
          if mask l then ENNReal.ofReal (s ^ jetWordOrder l *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            (initialEndpointChild X Y k i ⟨[], n + 1, l, Prod.snd ∘ y.val⟩).cutoffMass F w else 0
        else 0
      have hf (l : Fin (n + 1) → JetLeg) :
          (∑' y, f l y) = if mask l then Item5OrdinaryRow.slice
            (fun v => (initialEndpointChild X Y k i v.slot).cutoffMass F w) κ s l else 0 := by
        have h := Item5OrdinaryRow.pinned_slice_eq_of_recenter
          (fun l y => (A ⟨[], n + 1, l, y⟩).cutoffMass F w) hA κ s p l mask
        refine Eq.trans ?_ h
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
            (initialEndpointChild X Y k i ⟨[], n, Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0) =
        (∑' y : {y : Fin n' → JetLeg × Pt // (y (Fin.cast hh p)).2 = 0},
          if mask (Prod.fst ∘ y.val ∘ Fin.cast hh) then ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            (initialEndpointChild X Y k i ⟨[], n', Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0) := by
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
    simp only [initialEndpointEmptySlice, hg, mul_ite, mul_zero]
    exact le_rfl
  · intro π h z x α v e
    refine ⟨fun p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep 0 p, ?_, ?_⟩
    · intro u p
      by_cases hik : i = k
      · subst i
        exact (congrArg (e * ·) (rootedRequestMass_emptyMarked_eq_zeroAnchor_of_current X Y 0 d pivot
          v k rfl hh hΓ hi F κ τ keep u p)).le
      · exact (congrArg (e * ·) (rootedRequestMass_emptySibling_eq_zeroAnchor_of_current X Y 0 d pivot
          v k i rfl hik hh hΓ hi F κ τ keep u p)).le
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
      have hmass : (initialEndpointChild X Y k i S).cutoffMass F w =
          (initialEndpointChild X Y k i Q).cutoffMass F w := by
        rw [hS]
        exact hA l y shift
      have hlegs : α ∘ (a.words i).get = l := relativeOccurrence_childLegs a pivot owner z i
      have hsum := rootedRequestMass_tsum_eq_cutoffMass X Y 0 d pivot v F κ τ i keep 0
      rw [ENNReal.tsum_mul_left, hsum]
      dsimp only [v, item5BranchAddressAt]
      dsimp only at hcov
      rw [hcov, hcover]
      have hreq := initialEndpointRequest_cutoffMass X Y hh hΓ hz d pivot v k i rfl hc F w 0
      rw [hreq, hmass]
      change e * (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) *
        (if d.mask i l then (initialEndpointChild X Y k i Q).cutoffMass F w else 0)) ≤ U (z i)
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      have hg : 0 ≤ g := by unfold g sineBranchDegreeWeight; positivity
      have hE : e = ENNReal.ofReal g * ENNReal.ofReal (s ^ jetWordOrder l) := by
        unfold e
        rw [hlegs, ENNReal.ofReal_mul hg]
      rw [hE]
      change _ ≤ ENNReal.ofReal g * (if d.mask i l then ENNReal.ofReal
        (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) *
        (initialEndpointChild X Y k i Q).cutoffMass F w else 0)
      rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
      by_cases hm : d.mask i l <;> simp only [hm, ite_true, ite_false, mul_zero] <;>
        exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
