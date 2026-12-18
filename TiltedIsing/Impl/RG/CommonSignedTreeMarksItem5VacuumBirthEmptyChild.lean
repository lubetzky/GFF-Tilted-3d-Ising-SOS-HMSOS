-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EmptyAllocatedBirthChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import Mathlib.Tactic

/-! # Empty selected scalar births at the original child pivot -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel (emptyBirthRelativeMass)

/-- Recenter the selected child of any scalar birth with an empty source
allocation, retaining the actual mark and predecessor cutoff. The right
side depends on the relative field tuple and the ordered component. -/
theorem vacuumEmptyBirthChild_le_relativeMass {D : KernelChart} {r m : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = [])
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b) (keep : List (Option ℕ) → Prop) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun k => X.history k.val
    let K : Hist j := fun k => Y.history k.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let a := d.family
    let s := infraredScale D.shell j
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl i⟩, z, x⟩
    let S := item5RootedBranchChildRequest a d.vacuumPivot owner u z x i
    let α k := (jetKernelOneStepRelativeOccurrence a d.vacuumPivot (fun t => (z t).1) k).1
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤
      ENNReal.ofReal (sineBranchDegreeWeight b s (a.words i).length) *
        emptyBirthRelativeMass X H K (X.source j) (Y.source j) a d.mask i (c i) α
          (Prod.snd ∘ (z i).1.val) F κ τ keep := by
  intro X Y H K ζ ξ a s v S α hζ hξ hmax
  let out := (item5VacuumRootedLabelEquiv d u).symm v
  let l (t : _) : JetLeg := (Fin.cast d.vacuum t).elim0
  let f (t : _) : Pt := (Fin.cast d.vacuum t).elim0
  let pos := jetKernelOneStepOccurrences out.2.2.2.1 l f
  let p := (item5PinnedBranchEquiv a d.vacuumPivot owner u).symm (z, x)
  let y := (z i).1.val
  let base := item5BranchAbsolutePivot u z x i
  let field (k : Fin (a.words i).length) := (pos ((a.words i).get k)).2
  let Q₀ := out.2.childSlot l f i
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let g := sineBranchDegreeWeight b s (a.words i).length
  have hp : pos = p.1 := congrArg Prod.fst (item5VacuumRootedLabelEquiv_symm_complete d u v)
  have hslot : Q₀ = S := item5VacuumRootedLabelEquiv_symm_childSlot d u v i
  have hS : S = ⟨[], (a.words i).length, Prod.fst ∘ y, fun t => (y t).2 + base⟩ := by
    unfold S item5RootedBranchChildRequest
    rw [hi]
    rfl
  have hw : subword _ out.2.1 i = [] :=
    congrArg Item5RemainderSlot.word (hslot.trans hS)
  have hα : Prod.fst ∘ pos = α := by
    rw [hp]
    funext t
    obtain ⟨⟨k, j⟩, rfl⟩ := a.wordSlotsEquiv.surjective t
    change (p.1 ((a.words k).get j)).1 = (jetKernelOneStepRelativeOccurrence
      a d.vacuumPivot (fun t => (z t).1) ((a.words k).get j)).1
    rw [show p.1 ((a.words k).get j) = _ from
      item5PinnedBranchEquiv_symm_word a d.vacuumPivot owner u z x k j]
    unfold jetKernelOneStepRelativeOccurrence
    have ht : (⟨a.owner ((a.words k).get j), a.wordSlot ((a.words k).get j)⟩ :
        Σ t : Fin (r + 1), Fin (a.words t).length) = ⟨k, j⟩ :=
      a.wordSlotsEquiv.injective (a.get_wordSlot _)
    exact (congrArg (fun t : Σ k : Fin (r + 1), Fin (a.words k).length =>
      ((z t.1).1.val t.2).1) ht).symm
  have hpos (k : Fin (a.words i).length) : field k = (y k).2 + base := by
    unfold field
    rw [hp]
    exact congrArg Prod.snd (item5PinnedBranchEquiv_symm_word a d.vacuumPivot owner u z x i k)
  have hrel : (fun k => field k - field (d.vacuumPivot i)) = Prod.snd ∘ y := by
    funext k
    rw [hpos k, hpos (d.vacuumPivot i), (z i).1.property, zero_add, add_sub_cancel_right] <;> rfl
  have hc : out.2.2.2.2.1 i (Finset.mem_univ i) = c i := rfl
  have hm : out.2.2.2.2.2 = .inl i := rfl
  have Hmass := out.2.cutoffMass_emptyAllocatedBirthChild_le_relativeMass P Q d.mask l f i hm hw
    (d.vacuumPivot i) F κ τ keep hζ hξ hmax
  let req := out.2.childRequests (D := D) H K (X.source j) (Y.source j) d.mask l f i
  let A := (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) none req).cutoffMass F w
  change ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ pos ∘ (a.words i).get) *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s field))) * A ≤
      emptyBirthRelativeMass X H K (X.source j) (Y.source j) a d.mask i
        (out.2.2.2.2.1 i (Finset.mem_univ i)) (Prod.fst ∘ pos)
        (fun t => field t - field (d.vacuumPivot i)) F κ τ keep at Hmass
  have hjet : Prod.fst ∘ pos ∘ (a.words i).get = α ∘ (a.words i).get :=
    congrArg (fun l => l ∘ (a.words i).get) hα
  rw [hjet, hα, hrel, hc] at Hmass
  have hsites : item5ChildSites a s (Prod.snd ∘ pos)
      (anchor ∘ (((item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2)).get) out.2.1 i =
        wickSpatialSites s field := by
    rw [item5_childSites_eq_subword]
    have he : Q₀ = ⟨[], (a.words i).length, Prod.fst ∘ pos ∘ (a.words i).get, field⟩ := by
      unfold Q₀ Item5CenteredAddress.childSlot
      rw [hw]
      rfl
    change wickSpatialSites s Q₀.endpointPositions = _
    rw [he, Item5RemainderSlot.endpointPositions_nil]
  have hchild : childMass X Y j d u v F κ τ i keep =
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s field))) * A := by
    let e := (item5VacuumPinnedWord out.1).1 :: (item5VacuumPinnedWord out.1).2
    let selected : Bool := match out.2.2.2.2.2 with
      | .inl t => decide (i = t)
      | .inr _ => false
    let site := if j ≠ 0 ∧ subword e out.2.1 i = [] ∧ selected = false then some j else none
    change ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites a s (Prod.snd ∘ pos) (anchor ∘ e.get) out.2.1 i))) *
      (Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) site req).cutoffMass F w = _
    have hsel : selected = true := by simp only [selected, hm, decide_true]
    have hsite : site = none := by simp only [site, hsel, Bool.true_eq_false, and_false, ite_false]
    rw [hsites, hsite]
  have hlegs : α ∘ (a.words i).get = S.legs := by
    rw [← hα]
    exact eq_of_heq (show HEq Q₀.legs S.legs from hslot ▸ HEq.rfl)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : 0 ≤ g := by unfold g sineBranchDegreeWeight; positivity
  have hdegree : S.degree = (a.words i).length := rfl
  have hzero : S.word.length = 0 :=
    congrArg (fun T : Item5RemainderSlot => T.word.length) hS
  have hdim (n : ℕ) : -engineeringDimension n 0 = (n : ℝ) / 2 - 2 := by
    unfold engineeringDimension
    simp
  have heb : childRequestWeight S b s = ENNReal.ofReal g * ENNReal.ofReal (s ^ jetWordOrder S.legs) := by
    change ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
      s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs) = _
    have hd : b ^ S.degree / S.degree.factorial * s ^ (-engineeringDimension S.degree S.word.length) = g := by
      rw [hzero, hdegree, hdim]
      unfold g sineBranchDegreeWeight
      ring
    rw [hd, ENNReal.ofReal_mul hg]
  have ht : 0 ≤ s ^ jetWordOrder (α ∘ (a.words i).get) := pow_nonneg hs.le _
  calc
    _ = ENNReal.ofReal g *
        (ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get) *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s field))) * A) := by
      rw [hchild, heb, ← hlegs, ENNReal.ofReal_mul ht]
      ac_rfl
    _ ≤ _ := mul_le_mul_right Hmass _

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
