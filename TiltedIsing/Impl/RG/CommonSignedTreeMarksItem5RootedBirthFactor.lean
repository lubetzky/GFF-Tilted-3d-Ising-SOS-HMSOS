-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchBirthRecenter

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthRequests
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity

/-! # The actual covariance mark on the rooted complete label -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At a rooted complete label the actual Wick factor reads the integrated
marked channel with one product of weights on the parent lines. The
allocation and occurrence factorials are independent of the placements.
For line and cofactor births, both paired tables use the same orientation. -/
theorem item5_rootedBranch_norm_wickFactor_mul_weight_eq
    {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent)
    (mark : Item5WickMark h)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : JetKernelOneStepPairingData D.p) (κ s : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let p₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let v := item5BranchAddressAt owner p h c mark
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
    let birth := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (item5CenteredCovariance g.value L p₀)
        (item5CenteredCovariance g'.value L p₀) mark
    ‖v.wickFactor (D := D) H H' Γ Γ' mask g.value g'.value l y‖ * weight p.1 =
      ‖normalizer‖ * (‖birth‖ * weight p₀) := by
  intro p p₀ v l y L normalizer weight birth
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
  let channel (w : Fin (q + q + n) → JetLeg × Pt) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (item5CenteredCovariance g.value K w)
        (item5CenteredCovariance g'.value K w) mark
  have he' : e.length = m + 1 := List.length_ofFn
  have hnorm : ‖v.wickFactor (D := D) H H' Γ Γ' mask g.value g'.value l y‖ =
      ‖normalizer‖ * ‖channel p.1‖ := by
    have hf := Item5CenteredAddress.norm_wickFactor_eq_integratedMark
      (D := D) v H H' Γ Γ' mask g.value g'.value l y
    dsimp only at hf
    rw [hpos] at hf
    change _ = ‖(e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * (∏ i, ((subword e v.1 i).length.factorial : ℂ))‖ *
        ‖channel p.1‖ at hf
    simp only [he', hlen] at hf
    exact hf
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
  have hmove : ‖channel p.1‖ * weight p.1 = ‖channel p₀‖ * weight p₀ :=
    item5PinnedBranchEquiv_symm_weightedCovarianceMark a h pivot owner u z x g g' K K κ s mark
  have hbirth : channel p₀ = birth := by
    simp only [channel, birth, hK]
  rw [hnorm, mul_assoc, hmove, hbirth]

end TiltedIsing.Impl.RG.Packet3
