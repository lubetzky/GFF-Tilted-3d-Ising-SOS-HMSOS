-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceEmptyLabels

/-! # Color slices of the empty covariance child on a positive shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The empty allocation at a covariance birth uses the ordinary new-side
label budget, including every selected local component. The displacement
radius is charged to the same child before summing its relative requests. -/
theorem rootedRequestMass_emptyCovariance_env_and_colorSum_of_regularMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let t := j + 1
    let s := infraredScale D.shell t
    let H : Hist t := fun u => Y.history u.val
    let ζ := 1 + KernelChart.z H
    let a := d.family
    let Z u := Item5ChildAllocation (L := JetLeg) a pivot owner u
    let g := sineBranchDegreeWeight b s (a.words i).length
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (Y.inheritedOrdinaryRegularRows Y t F τ keep k i) κ b s s < ⊤ →
    (D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => Y.inheritedTaylorChild Y t F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ U U' : Z i → ENNReal,
      (∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ u, Z u) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
        (mark : Fin h.1.val.toList.length ⊕
          (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
        let α u := (jetKernelOneStepRelativeOccurrence a pivot (fun u => (z u).1) u).1
        let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (Y.source t) [] (c i)) i (fun u => (α u, 0))).1
        Env (fun u p => e * rootedRequestMass X Y t d pivot v F κ τ i keep u p) (U (z i)) ∧
          ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U' (z i)) ∧
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          emptyChildLabelMass Y Y j F κ τ b R keep k i (c i) (d.degree i) l else 0 := by
  intro t s H ζ a Z g hζ hreg hTaylor
  obtain ⟨U, V, hrow, hsum⟩ := rootedRequestMass_empty_env_and_colorSum_of_regularMass
    Y Y j rfl rfl d pivot owner k i hi c hc F κ τ b R hb hR keep hζ hreg hTaylor
  refine ⟨U, V, ?_, hsum⟩
  intro π h z x mark α v e L
  let v' : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
  obtain ⟨hv', hprice⟩ := hrow π h z x
  refine ⟨?_, hprice⟩
  refine ⟨fun p => e * rootedRequestMass X Y t d pivot v F κ τ i keep 0 p, ?_, ?_⟩
  · intro u p
    exact (congrArg (e * ·) (rootedRequestMass_emptyCovariance_eq_zeroAnchor X Y t d pivot
      v i mark rfl hi F κ τ keep u p)).le
  · have heq := rootedRequestMass_covariance_tsum_eq_diagonalSibling X Y t d pivot
      π owner h c z x mark k i hik F κ τ keep 0
    rw [ENNReal.tsum_mul_left, heq, ← ENNReal.tsum_mul_left]
    exact hv'.tsum_le 0

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
