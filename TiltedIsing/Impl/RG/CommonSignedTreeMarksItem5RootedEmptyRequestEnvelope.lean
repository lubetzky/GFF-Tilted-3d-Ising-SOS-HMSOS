-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyMarked

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedOrdinaryEnvelope

/-! # The normalized occurrence envelope for an empty marked allocation -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5CenteredAddress (unaryInheritedRequests)
open Item5RemainderSlot (trimOccurrenceMass)

/-- The sum over the transported ordered request occurrences gives the
child's cutoff mass with its original joined cover and segment weights. -/
theorem rootedRequestMass_tsum_eq_cutoffMass
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (F : Item5Cutoff)
    (κ τ : ℝ) (i : Fin (r + 2)) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    let addr := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
    let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ q.1)
        (anchor ∘ (List.ofFn q.2.val).get) addr.1 i)))
    (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
      cover * (rootedRequestFamily X Y j d pivot v u i).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  intro q addr cover
  let A := rootedRequestFamily X Y j d pivot v u i
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let E := rootedRequestEquiv X Y j d pivot v u i
  let f := trimOccurrenceMass A F w 1
  let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l x = q.1 :=
    @placement_fields d.pairs d.external m u q
  have hm (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
      rootedRequestMass X Y j d pivot v F κ τ i keep u a = cover * f (E a) := by
    refine congrArg (fun z => ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites d.family (infraredScale D.shell j) (Prod.snd ∘ z)
        (anchor ∘ (List.ofFn q.2.val).get) addr.1 i))) * f (E a)) hz
  calc
    _ = ∑' a, cover * f (E a) := tsum_congr hm
    _ = cover * ∑' a, f a := by rw [ENNReal.tsum_mul_left, E.tsum_eq f]
    _ = _ := congrArg (cover * ·) ((tsum_trimOccurrenceMass_eq A F w 1).trans (one_mul _))

/-- With no source on the selected child, use the ordinary predecessor
at its own field pivot. Its normalized occurrence envelope is uniform
in the parent first-source pin and the cap is summed over the child's
relative configuration. The same construction applies to the marked
tag restriction, including a cap of zero. -/
theorem rootedRequestMass_emptyMarked_env_of_predecessor
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (hi : item5AllocationSlots owner k = []) (hh : X.history j = Y.history j)
    (hΓ : X.source j = Y.source j)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b : ℝ) (cap : ENNReal) :
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let A := X.addressRemainderChange Y j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    Item5OrdinaryRow.mass (fun p => (A p.slot).cutoffMass F w) κ b s s ≤ cap →
    ∃ B : Item5ChildAllocation (L := JetLeg) d.family pivot owner k → ENNReal,
      (∑' y, B y) ≤ ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words k).length / 2)‖ₑ * cap ∧
      ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
        (c : Fin (r + 2) → Item5InputComponent)
        (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let n := (d.family.words k).length
        let l := Prod.fst ∘ (z k).1.val
        let E := ENNReal.ofReal (b ^ n / n.factorial * s ^ (-engineeringDimension n 0) *
          s ^ jetWordOrder l)
        Env (fun u a => E * rootedRequestMass X Y j d pivot v F κ τ k keep u a) (B (z k)) := by
  intro s H A w hmass
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ ((d.family.words k).length / 2)‖ₑ
  have hdegree : 2 ≤ (d.family.words k).length := by rw [d.length]; exact Nat.le_add_left 2 _
  obtain ⟨B, hB, hpoint⟩ := item5_rootedBranch_emptyOrdinary_envelope_of_mass d.family pivot owner k
    hi hdegree (fun p => (A p).cutoffMass F w)
    (fun _ l x v => X.addressRemainderChange_ordinary_recenter Y j F τ keep l x v)
    κ b s (div_pos D.shell.dStar.property (by positivity)) hmass
  refine ⟨fun y => N * B y, ?_, ?_⟩
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hB N
  intro π h c z x v n l E
  refine ⟨fun a => E * rootedRequestMass X Y j d pivot v F κ τ k keep 0 a, fun u a => ?_, ?_⟩
  · have hu := rootedRequestMass_emptyMarked_eq_zeroAnchor_of_current X Y j d pivot v k rfl
      hh hΓ hi F κ τ keep u a
    exact (congrArg (E * ·) hu).le
  · let p := (item5PinnedBranchEquiv d.family pivot owner 0).symm (z, x)
    let addr := item5BranchAddressAt owner p h c (.inl k)
    let S := item5RootedBranchChildRequest d.family pivot owner 0 z x k
    let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites d.family s (Prod.snd ∘ p.1) (anchor ∘ (List.ofFn p.2.val).get) addr.1 k)))
    let ζ := rootedSiblingFactor H d pivot v k 0
    let req := rootedRequestFamily X Y j d pivot v 0 k
    let M := Item5ChildRequest.addressList (X.addressRemainder j) (Y.addressRemainder j) A
      none (unaryInheritedRequests S ζ)
    have hreq : req = M := by
      have hr := rootedRequest_eq_inheritedMarked_of_current X Y j d pivot v 0 k rfl hh hΓ
      exact congrArg (fun R => Item5ChildRequest.addressList (X.addressRemainder j)
        (Y.addressRemainder j) A R.1 R.2) hr
    have hm : M.cutoffMass F w = ‖ζ‖ₑ * (A S).cutoffMass F w := by
      let R := unaryInheritedRequests S ζ
      let child (i : Fin 3) := Item5ChildRequest.addressFamily
        (X.addressRemainder j) (Y.addressRemainder j) A none (R.get i)
      unfold M Item5ChildRequest.addressList
      rw [Item5AddressFamily.cutoffMass_bind]
      change (∑ i : Fin 3, (child i).cutoffMass F w) = _
      have h₀ : child 0 = Item5AddressFamily.single 0 := rfl
      have h₁ : child 1 = (X.addressRemainder j S).scale 0 := rfl
      have h₂ : child 2 = (A S).scale ζ := rfl
      have hz : (Item5AddressFamily.single 0).cutoffMass F w = 0 := by
        simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
      rw [Fin.sum_univ_three, h₀, h₁, h₂, hz]
      simp only [Item5AddressFamily.cutoffMass_scale, enorm_zero, zero_mul, zero_add]
    have hζ : ‖ζ‖ₑ ≤ N := by
      unfold ζ rootedSiblingFactor
      dsimp only
      split
      · exact le_rfl
      · simp only [enorm_zero]; exact zero_le
    have he : ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
        s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs) = E := by
      have hnil : S.word = [] := by
        change ((item5AllocationSlots owner k).map (z k).2).map _ = []
        simp only [hi, List.map_nil]
      change ENNReal.ofReal (b ^ n / n.factorial *
        s ^ (-engineeringDimension n S.word.length) * s ^ jetWordOrder l) = E
      simp only [hnil, List.length_nil, E]
    have hsum : (∑' a, rootedRequestMass X Y j d pivot v F κ τ k keep 0 a) =
        cover * req.cutoffMass F w :=
      rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ k keep 0
    have hcap : E * (cover * (A S).cutoffMass F w) ≤ B (z k) := by
      rw [← he]
      exact hpoint 0 z x
    rw [ENNReal.tsum_mul_left, hsum, hreq, hm]
    calc
      _ = ‖ζ‖ₑ * (E * (cover * (A S).cutoffMass F w)) := by ac_rfl
      _ ≤ N * B (z k) := mul_le_mul' hζ hcap

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
