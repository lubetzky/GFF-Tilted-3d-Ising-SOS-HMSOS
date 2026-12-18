-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveColorSlices
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices

/-! # Source allocations in a complete shell-zero scalar row -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- A single positive source slice works for all shell-zero Wick marks
selecting the same endpoint family. Its spatial estimate is uniform
over the parent anchor and over the independently restored pivots. -/
theorem childMass_zero_positiveSlices_of_endpointEnvelope {D : KernelChart} {r m o : ℕ}
    (X Y : Item5PrimitivePrefix D) (hX : (X.history 0).2 = 0) (hY : (Y.history 0).2 = 0)
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b) (keep : List (Option ℕ) → Prop)
    (E : Item5RemainderSlot → Item5AddressFamily) (cap : ENNReal) :
    let s := infraredScale D.shell 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Env (fun u (p : Item5RelativeSourceSlot o) =>
      p.weight κ b s s u * (E (p.atAnchor u)).cutoffMass F w) cap →
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal, (∑' n, ∑ l, A n l) ≤ cap ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (h : ChannelIx d.family) (mark : Item5WickMark h)
            (_hE : mark.initialRequestFamily X Y i = E)
            (c : Fin (r + 1) → Item5InputComponent) (_hc : c i = .regular)
            (u : Pt) (z : ∀ t, Z t) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, mark⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y 0 d u v F κ τ i keep ≤ U (z i) := by
  intro s w hEnv
  obtain ⟨B, hpoint, hsum⟩ := hEnv
  refine ⟨fun n l => ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩,
    (item5RelativeSourceSlot_tsum_colorSlices_eq B).trans_le hsum, ?_⟩
  intro d Z
  let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i)
  let U (z : Z i) := if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0
  refine ⟨U, (tsum_positiveAllocation_mask_eq_colorSlice d owner i ho B).le, ?_⟩
  intro h mark hE c hc u z x v S
  let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
  have hS : S = (P (z i)).atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family d.vacuumPivot owner i ho
        (d.length i) u z x)
  have hweight := weight_eq_childRequestWeight_mul_cover d owner i ho u z x κ b s hb
    (div_pos D.shell.dStar.property (by positivity))
  dsimp only at hweight
  have hmask : d.mask i S.legs ↔ d.mask i (Prod.fst ∘ (z i).1.val) := Iff.rfl
  rw [childMass_zero_eq_initialRequest X Y hX hY d u v i hc F κ τ keep]
  change childRequestWeight S b s *
    (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
      (if d.mask i S.legs then ((mark.initialRequestFamily X Y i) S).cutoffMass F w else 0)) ≤
    if d.mask i (Prod.fst ∘ (z i).1.val) then B (P (z i)) else 0
  rw [hE, hmask]
  split_ifs
  · rw [← mul_assoc, ← hweight, hS]
    exact hpoint y (P (z i))
  · simp only [mul_zero, le_rfl]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
