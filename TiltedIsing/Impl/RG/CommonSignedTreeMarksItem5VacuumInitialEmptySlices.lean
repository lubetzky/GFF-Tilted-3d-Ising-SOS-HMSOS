-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRecenter
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import Mathlib.Tactic.Ring

/-! # Empty allocations in a complete shell-zero scalar row -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The mass of a shell-zero empty request can be read at any field
pivot. This includes the endpoint difference and either untouched side,
with their own original tag and internal connecting tree. -/
theorem Item5WickMark.initialRequestFamily_empty_recenter {D : KernelChart} {r q n k : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {h : ChannelIx a}
    (mark : Item5WickMark h) (X Y : Item5PrimitivePrefix D) (i : Fin (r + 1))
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (l : Fin k → JetLeg) (x : Fin k → Pt) (t : Pt) :
    let E := mark.initialRequestFamily X Y i
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (E ⟨[], k, l, fun j => x j + t⟩).cutoffMass F w = (E ⟨[], k, l, x⟩).cutoffMass F w := by
  intro E w
  unfold E Item5WickMark.initialRequestFamily
  cases mark with
  | inl k =>
    by_cases hi : i = k
    · simpa only [hi, ite_true] using X.addressRemainderChange_zero_ordinary_recenter Y F τ keep l x t
    · simpa only [hi, ite_false] using
        (if i < k then Y else X).addressRemainder_zero_ordinary_recenter F τ keep l x t
  | inr _ => exact Y.addressRemainder_zero_ordinary_recenter F τ keep l x t

namespace Item5VacuumRootedLabel

private theorem initialEmptyPinned_tsum {D : KernelChart}
    (E : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ κ s : ℝ)
    (keep : List (Option ℕ) → Prop) {n k : ℕ} (he : n = k + 2)
    (p : Fin n) (mask : (Fin n → JetLeg) → Prop)
    (hE : ∀ (l : Fin n → JetLeg) x (t : Pt),
      let w := Item5AddressFamily.allSegmentsWeight D τ keep
      (E ⟨[], n, l, fun j => x j + t⟩).cutoffMass F w = (E ⟨[], n, l, x⟩).cutoffMass F w) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (∑' y : {y : Fin n → JetLeg × Pt // (y p).2 = 0},
      if mask (Prod.fst ∘ y.val) then
        ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ y.val) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
            (E ⟨[], n, Prod.fst ∘ y.val, Prod.snd ∘ y.val⟩).cutoffMass F w else 0) =
      ∑ l, if mask (l ∘ Fin.cast he) then
        Item5OrdinaryRow.slice (fun v => (E v.slot).cutoffMass F w) κ s l else 0 := by
  subst n
  intro w
  let I := {y : Fin (k + 2) → JetLeg × Pt // (y p).2 = 0}
  let f (l : Fin (k + 2) → JetLeg) (y : I) :=
    if Prod.fst ∘ y.val = l ∧ mask l then
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y.val)))) *
        (E ⟨[], k + 2, l, Prod.snd ∘ y.val⟩).cutoffMass F w else 0
  have hf (l : Fin (k + 2) → JetLeg) : (∑' y, f l y) = if mask l then
      Item5OrdinaryRow.slice (fun v => (E v.slot).cutoffMass F w) κ s l else 0 :=
    Item5OrdinaryRow.pinned_slice_eq_of_recenter
      (fun l x => (E ⟨[], k + 2, l, x⟩).cutoffMass F w) hE κ s p l mask
  change _ = ∑ l, if mask l then Item5OrdinaryRow.slice
    (fun v => (E v.slot).cutoffMass F w) κ s l else 0
  simp_rw [← hf]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply tsum_congr
  intro y
  simp only [f, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A fixed endpoint family supplies the empty child slice for every
vacuum color and mark choosing that family. The bound uses only the
relative child positions and the original tag on that family. -/
theorem childMass_zero_emptySlices_of_recenter {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = [])
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b) (keep : List (Option ℕ) → Prop)
    (E : Item5RemainderSlot → Item5AddressFamily) (d : SourceRGVacuumColorDatum (r + 1)) :
    let s := infraredScale D.shell 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
    let n := (d.family.words i).length
    (∀ (l : Fin n → JetLeg) x (t : Pt),
      (E ⟨[], n, l, fun j => x j + t⟩).cutoffMass F w = (E ⟨[], n, l, x⟩).cutoffMass F w) →
    ∃ U : Z i → ENNReal,
      (∑' z, U z) ≤
        (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          ENNReal.ofReal (sineBranchDegreeWeight b s (d.degree i + 2)) *
            Item5OrdinaryRow.slice (fun p => (E p.slot).cutoffMass F w) κ s l else 0) ∧
      ∀ (h : ChannelIx d.family) (mark : Item5WickMark h)
        (_hE : mark.initialRequestFamily X Y i = E)
        (c : Fin (r + 1) → Item5InputComponent) (_hc : c i = .regular)
        (u : Pt) (z : ∀ t, Z t) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, mark⟩, z, x⟩
        let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
        childRequestWeight S b s * childMass X Y 0 d u v F κ τ i keep ≤ U (z i) := by
  intro s w Z n hE
  let g := sineBranchDegreeWeight b s n
  let I := {y : Fin n → JetLeg × Pt // (y (d.vacuumPivot i)).2 = 0}
  let M (y : I) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    if d.mask i l then ENNReal.ofReal (s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (E ⟨[], n, l, x⟩).cutoffMass F w else 0
  let U (z : Z i) := ENNReal.ofReal g * M z.1
  refine ⟨U, ?_, ?_⟩
  · have hinj : Function.Injective (fun z : Z i => (z.1 : I)) := by
      intro z z' he
      apply Prod.ext he
      funext k
      have hp := item5AllocationSlots_mem owner i k
      rw [hi] at hp
      exact False.elim (List.not_mem_nil hp)
    rw [show (∑' z, U z) = ENNReal.ofReal g * (∑' z : Z i, M z.1) from ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective hinj M) _).trans ?_
    have hslice := initialEmptyPinned_tsum E F τ κ s keep (d.length i) (d.vacuumPivot i) (d.mask i) hE
    change (∑' y, M y) = _ at hslice
    rw [hslice, Finset.mul_sum]
    have hg : g = sineBranchDegreeWeight b s (d.degree i + 2) :=
      congrArg (sineBranchDegreeWeight b s) (d.length i)
    apply Finset.sum_le_sum
    intro l _
    have hm : d.mask i (l ∘ Fin.cast (d.length i)) ↔ jetKernelOneStepWordColorMask (d.color i) l := by
      constructor
      · intro h j
        simpa only [SourceRGVacuumColorDatum.mask, Function.comp_apply, Fin.cast_cast,
          Fin.cast_eq_self] using h (Fin.cast (d.length i).symm j)
      · exact fun h j => h (Fin.cast (d.length i) j)
    rw [hm, hg, mul_ite, mul_zero]
  · intro h mark hmark c hc u z x v S
    let l := Prod.fst ∘ (z i).1.val
    let y := Prod.snd ∘ (z i).1.val
    let t := item5BranchAbsolutePivot u z x i
    let Q : Item5RemainderSlot := ⟨[], n, l, y⟩
    have hS : S = Q.translateSources t := by
      simp only [S, item5RootedBranchChildRequest, hi, List.map_nil]
      rfl
    have hcover : wickSpatialLength (wickSpatialSites s S.endpointPositions) =
        wickSpatialLength (wickSpatialSites s y) := by
      rw [hS]
      change wickSpatialLength (wickSpatialSites s
        (⟨[], n, l, fun k => y k + t⟩ : Item5RemainderSlot).endpointPositions) = _
      rw [Item5RemainderSlot.endpointPositions_nil]
      exact wickSpatialLength_sites_translate s y t
    have hcut : (E S).cutoffMass F w = (E Q).cutoffMass F w := by
      rw [hS]
      exact hE l y t
    have hweight : childRequestWeight S b s = ENNReal.ofReal (g * s ^ jetWordOrder l) := by
      rw [hS]
      have he : -engineeringDimension n 0 = (n : ℝ) / 2 - 2 := by
        simp [engineeringDimension]
      change ENNReal.ofReal (b ^ n / n.factorial * s ^ (-engineeringDimension n 0)
        * s ^ jetWordOrder l) = _
      rw [he]
      unfold g sineBranchDegreeWeight
      congr 1
      ring
    rw [childMass_zero_eq_initialRequest X Y hX hY d u v i hc F κ τ keep]
    change childRequestWeight S b s *
      (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
        (if d.mask i S.legs then ((mark.initialRequestFamily X Y i) S).cutoffMass F w else 0)) ≤ U (z i)
    have hlegs : S.legs = l := rfl
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hg : 0 ≤ g := by unfold g sineBranchDegreeWeight; positivity
    rw [hweight, hmark, hcut, hlegs, hcover, ENNReal.ofReal_mul hg]
    unfold U M
    change _ ≤ ENNReal.ofReal g * (if d.mask i l then ENNReal.ofReal (s ^ jetWordOrder l *
       Real.exp (κ * wickSpatialLength (wickSpatialSites s y))) * (E Q).cutoffMass F w else 0)
    rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
    split_ifs
    · exact le_of_eq (by ac_rfl)
    · simp only [mul_zero, le_refl]

end Item5VacuumRootedLabel

end TiltedIsing.Impl.RG.Packet3
