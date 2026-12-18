-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumCoverColor

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight
import Mathlib.Tactic

/-! # Sourced vacuum child sum at one canonical colour -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The tested coefficient of a single actual child request, read
in absolute coordinates. The request is determined by that child's
relative occurrence and its own pivot. -/
@[expose] noncomputable def packet9VacuumSourcedSlice
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (U : SourceWord → Raw) (κ b s : ℝ)
    (x : Pt) (z : Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i) : ENNReal :=
  let n := (d.family.words i).length
  let e j := item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j))
  let l := fun k : Fin n => (z.1.val k).1
  let p := fun k : Fin n => (z.1.val k).2 + x
  if d.mask i l then
    ENNReal.ofReal (‖U (List.ofFn e) n l p‖ * (b ^ n / n.factorial) *
      s ^ ((n : ℝ) / 2) * s ^ jetWordOrder l *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p (anchor ∘ e)))))
  else 0

/-- At one scalar colour, summing the actual rooted child request and
its source pivot gives the canonical mask slice of the fully tested
label mass. Source profiles retain their original occurrence order. -/
theorem packet9_tsum_vacuumSourcedSlice
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (U : SourceWord → Raw) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (∑' x : Pt, ∑' z : Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i,
      packet9VacuumSourcedSlice d owner i U κ b s x z *
        ∏ j : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i j).val
          (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j)))‖ₑ) =
      ∑ l, if d.mask i l then packet9TestedCoverLabelMass U
        (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s l else 0 := by
  have h := packet9_allocatedChild_testedCoverLabelMass d.family d.vacuumPivot owner i
    (rfl : (item5AllocationSlots owner i).length = _) (rfl : (d.family.words i).length = _)
    U A κ b s (d.mask i)
  simp only [finCongr_refl, Equiv.refl_apply, Equiv.trans_apply] at h
  rw [← h]
  apply tsum_congr
  intro x
  apply tsum_congr
  intro z
  dsimp only [packet9VacuumSourcedSlice]
  by_cases hm : d.mask i (fun k => (z.1.val k).1)
  · simp only [hm, ite_true]
    have hproduct :
        (∏ j : Fin (item5AllocationSlots owner i).length,
          ‖A (item5AllocationSlotsEquiv owner i j).val
            (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j)))‖ₑ) =
        ENNReal.ofReal (∏ j : Fin (item5AllocationSlots owner i).length,
          ‖A (item5AllocationSlotsEquiv owner i j).val
            (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i j)))‖) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      simp only [ofReal_norm]
    rw [hproduct, ← ENNReal.ofReal_mul (by positivity)]
  · simp only [hm, ite_false, zero_mul]

/-- The relative slice reads the same coefficient and cover as the
original rooted child request. It depends on the full placement
only through that child's own pivot. -/
theorem packet9VacuumSourcedSlice_eq_childRequest
    {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (U : SourceWord → Raw) (κ b s : ℝ) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) =
      if d.mask i S.legs then
        ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ * (b ^ S.degree / S.degree.factorial) *
          s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions)))
      else 0 := by
  intro S
  let t := item5BranchAbsolutePivot u z x i
  let e j := item5TranslateSource t ((z i).2 (item5AllocationSlotsEquiv owner i j))
  have hw : S.word = List.ofFn e := by
    change (((item5AllocationSlots owner i).map (z i).2).map (item5TranslateSource t)) = _
    rw [List.map_map, ← List.ofFn_getElem_eq_map]
    rfl
  let p (k : Fin (d.family.words i).length) := ((z i).1.val k).2 + t
  have hp : S.positions = p := rfl
  have hcover : wickSpatialSites s S.endpointPositions = wickSpatialSites s (Fin.append p (anchor ∘ e)) := by
    unfold Item5RemainderSlot.endpointPositions
    rw [hp, hw]
    exact Item5RelativeSourceSlot.append_sites_ofFn s p e
  rw [hcover, hp, hw]
  rfl

end TiltedIsing.Impl.RG.Weak51
end
