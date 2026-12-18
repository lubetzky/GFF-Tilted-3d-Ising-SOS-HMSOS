-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEmptyColorSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth

/-! # The empty new-side child of a vacuum covariance mark -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

open Item5BranchPlacementLabel

/-- For an empty allocation the first-source owner is a different child.
The original new-side requests therefore agree with the diagonal
untouched-sibling requests, including the local endpoint tag. -/
theorem covarianceEmptyChild_labelSlices_of_regularMass {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 1) → Item5InputComponent)
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun u => Y.history u.val
    let ζ := 1 + KernelChart.z H
    let a := d.family
    let Z t := Item5ChildAllocation (L := JetLeg) a d.vacuumPivot owner t
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (Y.inheritedOrdinaryRegularRows Y (j + 1) F τ keep (owner 0) i) κ b s s < ⊤ →
    (D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => Y.inheritedTaylorChild Y (j + 1) F τ keep (owner 0) i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ U V : Z i → ENNReal,
      (∀ (h : ChannelIx a) (u : Pt) (z : ∀ t, Z t) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
          (k : Fin h.1.val.toList.length ⊕
            (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))),
        let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
        let S := item5RootedBranchChildRequest a d.vacuumPivot owner u z x i
        childRequestWeight S b s * childMass X Y (j + 1) d u v F κ τ i keep ≤ U (z i) ∧
          ENNReal.ofReal ((parentOrientations X (j + 1) d owner z c i).elim 1 (fun _ => R)) *
            U (z i) ≤ V (z i)) ∧
      (∑' z, V z) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          emptyChildLabelMass Y Y j F κ τ b R keep (owner 0) i (c i) (d.degree i) l else 0 := by
  intro s H ζ a Z hζ hreg hTaylor
  have hik : i ≠ owner 0 := by
    intro he
    subst i
    have hmem := item5AllocationSlots_mem owner (owner 0) ⟨0, rfl⟩
    rw [hi] at hmem
    exact List.not_mem_nil hmem
  obtain ⟨U, V, hpoint, hsum⟩ := inheritedEmptyChild_labelSlices_of_regularMass
    Y Y j rfl rfl d owner (owner 0) i hi c hc F κ τ b R hb hR keep hζ hreg hTaylor
  refine ⟨U, V, ?_, hsum⟩
  intro h u z x k v S
  have hnew := childMass_covariance_eq_new X Y (j + 1) d owner h c i k z x u F κ τ keep
  have hdiag := childMass_inheritedSibling_eq_of_current Y Y (j + 1) d owner h c (owner 0) i hik
    z x rfl rfl u F κ τ keep
  dsimp only at hdiag hnew
  have hs : (if i < owner 0 then Y.addressRemainder (j + 1) else Y.addressRemainder (j + 1)) =
      Y.addressRemainder (j + 1) := ite_self _
  rw [hs] at hdiag
  have horient : parentOrientations X (j + 1) d owner z c i =
      parentOrientations Y (j + 1) d owner z c i := by
    unfold parentOrientations
    exact item5_centeredChild_orientation_congr _ _ _ _ i _
      (Item5CenteredState.component_slopeTag_eq _ _ _ _ _ _ _ _)
  rw [hnew.trans hdiag.symm, horient]
  exact hpoint h u z x

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
