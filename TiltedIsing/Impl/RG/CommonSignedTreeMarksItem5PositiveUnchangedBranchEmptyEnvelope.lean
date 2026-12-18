-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchEmptyRequest

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover

/-! # Ordinary label budgets for actual untouched empty allocations -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)
open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor
  rootedRequest_eq_inheritedSibling_of_current emptyChildLabelMass
  rootedRequestMass_empty_env_and_colorSum_of_regularMass)

variable {D : KernelChart} {r m : ℕ}

/-- The sum of the untouched request weights agrees with the ordinary
sibling sum on a diagonal prefix. This comparison keeps the local
shell tag and the same field pivot. -/
theorem rootedRequestMass_tsum_eq_diagonalSibling
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (k i : Fin (r + 2)) (hik : i ≠ k)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
    let v' : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
    (∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) =
      ∑' a, Item5BranchPlacementLabel.rootedRequestMass X X j d pivot v' F κ τ i keep u a := by
  intro v v'
  let H : Hist j := fun k => X.history k.val
  let S := rootedChildSlot d pivot v.geometry i u
  let L := rootedSiblingLocal D H (X.source j) d pivot v.geometry i u
  let ζ := rootedSiblingFactor H d pivot v.geometry i u
  let site := if j ≠ 0 ∧ S.word = [] then some j else none
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let old := X.addressRemainder j
  let zero : Item5RemainderSlot → Item5AddressFamily := fun _ => .single 0
  let B := rootedRequestFamily X j d pivot v u i
  let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
  have hrow : (∑' a, rootedRequestMass X j d pivot v F κ τ i keep u a) =
      cover * B.cutoffMass F w := by
    simp_rw [rootedRequestMass_eq_childCover X j d pivot v F κ τ i keep u]
    rw [ENNReal.tsum_mul_left, (rootedRequestEquiv X j d pivot v u i).tsum_eq]
    exact congrArg (cover * ·) ((tsum_trimOccurrenceMass_eq B F w 1).trans (one_mul _))
  have hv' := rootedRequest_eq_inheritedSibling_of_current X X j d pivot v' u k i rfl hik rfl rfl
  have join (side : Bool) :
      (addressList old old (X.addressRemainderChange X j) site
        (siblingRequests side S L ζ)).cutoffMass F w = B.cutoffMass F w := by
    change _ = (addressList old zero zero site (siblingRequests false S L ζ)).cutoffMass F w
    rw [addressList, addressList, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_bind]
    change (∑ q : Fin 2, (addressFamily old old (X.addressRemainderChange X j) site
      ((siblingRequests side S L ζ).get q)).cutoffMass F w) =
      ∑ q : Fin 2, (addressFamily old zero zero site
        ((siblingRequests false S L ζ).get q)).cutoffMass F w
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    cases side <;> cases site <;> rfl
  have hc :
      (Item5BranchPlacementLabel.rootedRequestFamily X X j d pivot v' u i).cutoffMass F w =
        B.cutoffMass F w := by
    unfold Item5BranchPlacementLabel.rootedRequestFamily
    rw [hv']
    exact join (decide (i < k))
  have hrow' := Item5BranchPlacementLabel.rootedRequestMass_tsum_eq_cutoffMass
    X X j d pivot v' F κ τ i keep u
  have hcover := congrArg (fun V => ENNReal.ofReal (Real.exp (κ * wickSpatialLength V)))
    (item5_rootedBranch_childCover_eq d.family pivot owner u z x i (infraredScale D.shell j))
  exact hrow.trans ((congrArg₂ (· * ·) hcover hc).symm.trans hrow'.symm)

/-- An empty allocation in an untouched branch uses the ordinary
field-pinned predecessor budget and its local shell tag. The
displacement radius is charged to this child's label slice. -/
theorem rootedRequestMass_empty_env_and_colorSum_of_regularMass
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (keep : List (Option ℕ) → Prop) :
    let t := j + 1
    let s := infraredScale D.shell t
    let H : Hist t := fun u => X.history u.val
    let ζ := 1 + KernelChart.z H
    let a := d.family
    let Z u := Item5ChildAllocation (L := JetLeg) a pivot owner u
    let g := sineBranchDegreeWeight b s (a.words i).length
    ζ ≠ 0 →
    Item5OrdinaryRow.mass (X.inheritedOrdinaryRegularRows X t F τ keep k i) κ b s s < ⊤ →
    (D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X t F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    ∃ U U' : Z i → ENNReal,
      (∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ u, Z u) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let α u := (jetKernelOneStepRelativeOccurrence a pivot (fun u => (z u).1) u).1
        let v : Item5UntouchedRootedLabel a m pivot := ⟨π, owner, h, c, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (X.source t) [] (c i)) i (fun u => (α u, 0))).1
        Env (fun u p => e * rootedRequestMass X t d pivot v F κ τ i keep u p) (U (z i)) ∧
          ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U' (z i)) ∧
      (∑' z, U' z) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ₑ *
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          emptyChildLabelMass X X j F κ τ b R keep k i (c i) (d.degree i) l else 0 := by
  intro t s H ζ a Z g hζ hreg hTaylor
  obtain ⟨U, V, hrow, hsum⟩ := Item5BranchPlacementLabel.rootedRequestMass_empty_env_and_colorSum_of_regularMass
    X X j rfl rfl d pivot owner k i hi c hc F κ τ b R hb hR keep hζ hreg hTaylor
  refine ⟨U, V, ?_, hsum⟩
  intro π h z x α v e L
  obtain ⟨hv', hprice⟩ := hrow π h z x
  refine ⟨?_, hprice⟩
  refine ⟨fun p => e * rootedRequestMass X t d pivot v F κ τ i keep 0 p, ?_, ?_⟩
  · intro u p
    exact (congrArg (e * ·) (rootedRequestMass_empty_eq_zeroAnchor X t d pivot
      v i hi F κ τ keep u p)).le
  · rw [ENNReal.tsum_mul_left, rootedRequestMass_tsum_eq_diagonalSibling X t d pivot
      π owner h c z x k i hik F κ τ keep 0, ← ENNReal.tsum_mul_left]
    exact hv'.tsum_le 0

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
