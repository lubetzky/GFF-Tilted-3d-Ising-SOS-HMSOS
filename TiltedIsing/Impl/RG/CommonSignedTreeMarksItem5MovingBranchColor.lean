-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingBranchAllocation

/-! # Exhaustion of a complete branching color before the exterior average -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Assemble the allocation limits into the unalternated production
color. Each ordered allocation retains its source factorial, and the
same sibling and occurrence normalizations multiply the finite and
infinite sums. -/
theorem Item5CenteredState.tendsto_centeredContraction_of_allocationLimits
    {ι : Type*} {L : Filter ι} {r q n j : ℕ} {D : KernelChart}
    (VF : ι → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (e : SourceWord)
    (Z : ι → Finset (Fin (q + q) → JetLeg × Pt))
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let S (owner : Fin e.length → Fin (r + 1)) :=
      Finset.univ.pi (fun i => selection D j (subword e owner i))
    let U (F : ι) (owner : Fin e.length → Fin (r + 1))
        (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) i :=
      (VF F).component H Γ (subword e owner i) (c i (Finset.mem_univ i))
    let K (W : Fin (r + 1) → Raw) :=
      jetKernelOneStepContraction a g (sourceRGRawMaskedInput a mask W) l x
    (∀ owner, Tendsto (fun F => ∑ h : ChannelIx a, ∑ c ∈ S owner, ∑ z ∈ Z F,
        item5CenteredRow a h mask g (U F owner c) (jetKernelOneStepOccurrences z l x)) L
      (𝓝 (K (fun i => V.prepared H Γ (subword e owner i))))) →
    Tendsto (fun F => item5CenteredContraction a mask (Z F) e g (selection D j)
      (fun f _ => (VF F).component H Γ f) l x) L
      (𝓝 (((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
        allocate e (V.prepared H Γ) K)) := by
  intro S U K hlim
  let weight (owner : Fin e.length → Fin (r + 1)) : ℂ :=
    ∏ i, ((subword e owner i).length.factorial : ℂ)
  let outer : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a
  let row (F : ι) (owner : Fin e.length → Fin (r + 1)) (h : ChannelIx a)
      (c : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
      (z : Fin (q + q) → JetLeg × Pt) :=
    item5CenteredRow a h mask g (U F owner c) (jetKernelOneStepOccurrences z l x)
  let A (F : ι) (owner : Fin e.length → Fin (r + 1)) :=
    ∑ h : ChannelIx a, ∑ c ∈ S owner, ∑ z ∈ Z F, row F owner h c z
  let P (owner : Fin e.length → Fin (r + 1)) :=
    K (fun i => V.prepared H Γ (subword e owner i))
  have hlim' (owner) : Tendsto (fun F => A F owner) L (𝓝 (P owner)) := hlim owner
  have hsum : Tendsto (fun F => outer * ∑ owner, weight owner * A F owner) L
      (𝓝 (outer * ∑ owner, weight owner * P owner)) :=
    (tendsto_const_nhds (x := outer)).mul
      (tendsto_finsetSum Finset.univ fun owner _ =>
        (tendsto_const_nhds (x := weight owner)).mul (hlim' owner))
  have htarget : outer * (∑ owner, weight owner * P owner) =
      ((r + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a *
        allocate e (V.prepared H Γ) K := by
    simp only [outer, weight, P, allocate]
    ac_rfl
  rw [htarget] at hsum
  refine hsum.congr fun F => ?_
  change outer * (∑ owner, weight owner * A F owner) =
    outer * (∑ owner, weight owner *
      ∑ h : ChannelIx a, ∑ z ∈ Z F, ∑ c ∈ S owner, row F owner h c z)
  refine congrArg (fun y : ℂ => outer * y) (Finset.sum_congr rfl fun owner _ => ?_)
  refine congrArg (fun y : ℂ => weight owner * y) (Finset.sum_congr rfl fun h _ => ?_)
  exact Finset.sum_comm

end TiltedIsing.Impl.RG.Packet3
