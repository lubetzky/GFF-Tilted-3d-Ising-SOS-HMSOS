-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRootedCovariance

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity

/-! # The inherited mark on the rooted complete label -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Recenter the complete Wick channel for an inherited mark at its
first source pin. The ordered source allocation and arity factorials
are pulled out once, and the same product of parent line weights is
read on the rooted placement. -/
theorem item5_rootedBranch_norm_inheritedWickFactor_mul_weight_eq
    {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent)
    (k : Fin (r + 1))
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : JetKernelOneStepPairingData D.p) (κ s : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let p₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let v := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
    let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
      ((item5AllocationSlots owner i).map (z i).2) (c i)) i p₀).1
    let normalizer : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let weight (w : Fin (q + q + n) → JetLeg × Pt) :=
      ∏ i, Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ w) i).1
        (wickLineSites h.2.val (Prod.snd ∘ w) i).2)
    let channel := renormalizedVertexBBFChannel a
      (item5CenteredCovariance g.value L p₀) h.1.val h.2.val
    ‖v.wickFactor (D := D) H H Γ Γ mask g.value g.value l y‖ * weight p.1 =
      ‖normalizer‖ * (‖channel‖ * weight p₀) := by
  intro p p₀ v l y L normalizer weight channel
  let e := List.ofFn p.2.val
  let W i := (item5AllocationSlots owner i).map (z i).2
  have he (i : Fin (r + 1)) : subword e v.1 i =
      (W i).map (item5TranslateSource (item5BranchAbsolutePivot u z x i)) :=
    item5PinnedBranchEquiv_symm_subword a pivot owner u z x i
  have hlen (i : Fin (r + 1)) : (subword e v.1 i).length =
      (item5AllocationSlots owner i).length := by rw [he]; simp only [W, List.length_map]
  have hpos : jetKernelOneStepOccurrences v.2.2.1 l y = p.1 := by
    funext i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · exact Fin.append_left _ _ k
    · exact (Fin.append_right _ _ k).trans Prod.mk.eta
  let K i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
    (subword e v.1 i) (c i)) i p.1).1
  have he' : e.length = m + 1 := List.length_ofFn
  have hw := v.wickFactor_inherited_eq_channel (D := D) H H Γ Γ mask g.value g.value l y k rfl
  dsimp only at hw
  rw [hpos] at hw
  change _ = (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a * (∏ i, ((subword e v.1 i).length.factorial : ℂ)) *
    renormalizedVertexBBFChannel a (item5CenteredCovariance g.value K p.1) h.1.val h.2.val at hw
  simp only [he', hlen] at hw
  have hlabel : Prod.fst ∘ p.1 = Prod.fst ∘ p₀ := by
    rw [item5PinnedBranchEquiv_symm_fields a pivot owner u z x]
    rfl
  have hK : K = L := by
    funext i
    let U := (Item5CenteredState.localState D).component H Γ (subword e v.1 i) (c i)
    let U₀ := (Item5CenteredState.localState D).component H Γ (W i) (c i)
    have hslope : U.slope.map Prod.fst = U₀.slope.map Prod.fst := by
      cases ci : c i <;> simp only [U, U₀, Item5CenteredState.component, ci]
    change (item5CenteredChild a mask U i p.1).1 = (item5CenteredChild a mask U₀ i p₀).1
    rw [item5_centeredChild_orientation_congr a mask U U₀ i p.1 hslope]
    unfold item5CenteredChild
    rw [hlabel]
    rcases U₀.slope with _ | ⟨⟨w, axis⟩, amplitude⟩
    · rfl
    · dsimp only
      split <;> rfl
  obtain ⟨hcov, hweight⟩ :=
    item5PinnedBranchEquiv_symm_weightedCovariance a h pivot owner u z x g L κ s
  rw [hK, hcov] at hw
  have hwgt : weight p.1 = weight p₀ := hweight
  rw [hw, norm_mul, hwgt, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
