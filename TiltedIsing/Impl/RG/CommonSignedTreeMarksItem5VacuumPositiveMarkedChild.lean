-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedSourceEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover

/-! # Positive inherited vacuum children on their own source pin -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

/-- The nonspatial part of the incoming child weight. The cover itself is
already in `childMass` on the original cutoff. -/
@[expose] noncomputable def childRequestWeight (S : Item5RemainderSlot)
    (b s : ℝ) : ENNReal :=
  ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
    s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs)

/-- Recentring a positive allocation makes its incoming weight the product
of the normalized coefficient weight and the original child cover. -/
theorem weight_eq_childRequestWeight_mul_cover {r m o : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (ho : (item5AllocationSlots owner i).length = o + 1)
    (u : Pt)
    (z : (k : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner k)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) :
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i) (z i)
    let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
    P.weight κ b s s y = childRequestWeight S b s *
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) := by
  intro S P y
  have hw := item5_rootedBranch_positiveChild_weight_eq
    d.family d.vacuumPivot owner u z x i ho (d.length i) κ b s s hb hs
  have hc := item5_rootedBranch_childCover_eq d.family d.vacuumPivot owner u z x i s
  exact hw.trans (congrArg (fun sites => childRequestWeight S b s *
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength sites))) hc)

/-- A positive inherited vacuum child uses the marked predecessor
envelope at the child's first source, even when a different child owns
the parent pin. One majorant works for every parent color, history and
placement. A failed child mask gives zero on the original cutoff. -/
theorem childMass_inheritedPositive_le_of_predecessor {r m o : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (k : Fin (r + 1)) (ho : (item5AllocationSlots owner k).length = o + 1)
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j)
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let A := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (item5RelativeOccurrenceRow A (T o) F w κ b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal, (∑' p, B p) ≤ cap ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (c : Fin (r + 1) → Item5InputComponent) (u : Pt)
        (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
        let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x k
        let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner k ho (d.length k) (z k)
        childRequestWeight S b s * childMass X Y j d u v F κ τ k keep ≤
          if c k = .regular ∧ d.mask k S.legs then
            ‖(1 + KernelChart.z (fun i : Fin (j + 1) => X.history i.val))⁻¹ ^
              (S.degree / 2)‖ₑ * B P
          else 0 := by
  intro s A T w hEnv
  obtain ⟨B, hB, hsum⟩ := item5RelativeCutoffMass_env_of_occurrences A T F w κ b s s hEnv
  refine ⟨B, hsum, ?_⟩
  intro d h c u z x v S P
  let y := item5BranchChildSourceAnchor owner k ho (z k).2 (item5BranchAbsolutePivot u z x k)
  let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions)))
  let N := ‖(1 + KernelChart.z (fun i : Fin (j + 1) => X.history i.val))⁻¹ ^ (S.degree / 2)‖ₑ
  have hS : S = P.atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x k).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family d.vacuumPivot owner k ho
        (d.length k) u z x)
  have hweight : P.weight κ b s s y = childRequestWeight S b s * W :=
    weight_eq_childRequestWeight_mul_cover d owner k ho u z x κ b s hb
      (div_pos D.shell.dStar.property (by positivity))
  rw [childMass_inheritedSelected_eq_of_current X Y j d owner h c k z x hH hΓ u F κ τ keep]
  change childRequestWeight S b s * (W * (if c k = .regular ∧ d.mask k S.legs then
      N * (A S).cutoffMass F w else 0)) ≤
    if c k = .regular ∧ d.mask k S.legs then N * B P else 0
  split_ifs with hmask
  · rw [← mul_assoc, ← hweight, mul_left_comm, hS]
    exact mul_le_mul_right (hB y P) N
  · rw [mul_zero, mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
