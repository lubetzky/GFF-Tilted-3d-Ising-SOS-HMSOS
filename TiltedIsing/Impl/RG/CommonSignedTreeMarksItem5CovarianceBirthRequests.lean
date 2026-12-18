-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchOccurrenceWeight

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign

/-! # Resolve the child requests and covariance factor of a fresh mark -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- A tree-line or residual-entry mark uses the new-side requests at
every child. The actual regular predecessor and its normalization agree
with the unmarked child on the same cutoff, including the local tag. -/
theorem cutoffMass_covarianceRequests_eq_unmarked (addr : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1))
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (site : Option ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let u : Item5CenteredUnmarkedAddress a e := ⟨addr.1, addr.2.1, addr.2.2.1, addr.2.2.2.1⟩
    (Item5ChildRequest.addressList old new marked site
      (addr.childRequests (D := D) H H' Γ Γ' mask l x i)).cutoffMass F w =
      (Item5ChildRequest.addressList new (fun _ => .single 0) (fun _ => .single 0) site
        (u.childRequests (D := D) H' Γ' mask l x i)).cutoffMass F w := by
  classical
  intro u
  let s := addr.childSlot l x i
  let c := addr.2.2.2.1 i (Finset.mem_univ i)
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let v := (Item5CenteredState.localState D).childPart H' Γ' s.word c a mask i z (.inr ())
  let b := if c = .regular ∧ mask i s.legs then (1 + KernelChart.z H')⁻¹ ^ (s.degree / 2) else 0
  have hm : addr.childRequests (D := D) H H' Γ Γ' mask l x i =
      [.localTerm v, .newRemainder s b] := by
    simp only [childRequests, hk, v, b, s, c, z]
  have hu : u.childRequests (D := D) H' Γ' mask l x i = [.localTerm v, .oldRemainder s b] := rfl
  rw [hm, hu, Item5ChildRequest.addressList, Item5ChildRequest.addressList,
    Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_bind]
  change (∑ i : Fin 2, (Item5ChildRequest.addressFamily old new marked site
    (([.localTerm v, .newRemainder s b] : List Item5ChildRequest).get i)).cutoffMass F w) =
    ∑ i : Fin 2, (Item5ChildRequest.addressFamily new (fun _ => .single 0)
      (fun _ => .single 0) site
      (([.localTerm v, .oldRemainder s b] : List Item5ChildRequest).get i)).cutoffMass F w
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  cases site <;> rfl

/-- After the complete signed sine covariances are formed, the norm of
the actual Wick prefactor is the allocation and degree normalization
times the norm of the integrated covariance mark. Both sides use the
same orientation because the complete component labels coincide. -/
theorem norm_wickFactor_eq_integratedMark (addr : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let c i := addr.2.2.2.1 i (Finset.mem_univ i)
    let U i := (Item5CenteredState.localState D).component H Γ (subword e addr.1 i) (c i)
    let L i := (item5CenteredChild a mask (U i) i z).1
    let h := addr.2.1
    let C := item5CenteredCovariance g L z
    let C' := item5CenteredCovariance g' L z
    let N : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * (∏ i, ((subword e addr.1 i).length.factorial : ℂ))
    ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ =
      ‖N‖ * ‖∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u C C' addr.2.2.2.2‖ := by
  intro z c U L h C C' N
  let V i := (Item5CenteredState.localState D).component H' Γ' (subword e addr.1 i) (c i)
  let L' i := (item5CenteredChild a mask (V i) i z).1
  have hor : L' = L := by
    funext i
    exact item5_centeredChild_orientation_congr a mask (V i) (U i) i z
      (Item5CenteredState.component_slopeTag_eq _ _ H' H Γ' Γ _ _)
  let ext := (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  let sign := a.wickSign * (contractionHistorySign h.2.val : ℂ)
  let J (G : Matrix (Fin q) (Fin q) ℂ) := ∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    item5WickMarkCovarianceFactor a h u C G addr.2.2.2.2
  change ‖N * (sign * J (item5CenteredCovariance g' L' z) * ext)‖ = ‖N‖ * ‖J C'‖
  rw [hor]
  change ‖N * (sign * J C' * ext)‖ = _
  have hsign : ‖sign * ext‖ = 1 := norm_sourceRGWickHistorySign a h
  rw [show sign * J C' * ext = (sign * ext) * J C' from mul_right_comm ..,
    norm_mul N, norm_mul (sign * ext), hsign, one_mul]

/-- Resolve the actual selected branch at a fresh covariance mark. The
common cutoff and ordered allocations are kept, and the tag is charged to
one of the new-side children. The current line weight is the sum of the
cover rate and the connecting rate. -/
theorem cutoffMass_covarianceBranch_tagged_le_unmarked (addr : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin addr.2.1.1.val.toList.length ⊕
      (Fin (q - addr.2.1.1.val.toList.length) × Fin (q - addr.2.1.1.val.toList.length)))
    (hk : addr.2.2.2.2 = .inr k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let u : Item5CenteredUnmarkedAddress a e := ⟨addr.1, h, addr.2.2.1, addr.2.2.2.1⟩
    let L i := (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
      (subword e addr.1 i) (addr.2.2.2.1 i (Finset.mem_univ i))) i z).1
    let N : ℂ := (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * (∏ i, ((subword e addr.1 i).length.factorial : ℂ))
    let birth := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h t (item5CenteredCovariance g L z)
        (item5CenteredCovariance g' L z) addr.2.2.2.2
    let A (i : Fin (r + 1)) :=
      let site := if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none
      Item5ChildRequest.addressList new (fun _ => .single 0) (fun _ => .single 0) site
        (u.childRequests (D := D) H' Γ' mask l x i)
    let tag (ts : List (Option ℕ)) := ∃ t ∈ ts, t ∈ tags
    let w := Item5AddressFamily.allSegmentsWeight D τ
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).cutoffMass F (w tag) ≤
    (ENNReal.ofReal (‖N‖ * ‖birth‖) *
      ∏ p, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) p).1
        (wickLineSites h.2.val (Prod.snd ∘ z) p).2))) *
      ∑ p, ∏ i, ENNReal.ofReal (Real.exp (κ * wickSpatialLength
        (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i))) *
        (A i).cutoffMass F (w (fun ts => i = p → tag ts)) := by
  intro s z h u L N birth A tag w
  have hbound := addr.cutoffMass_sourceBranch_tagged_le (D := D) H H' Γ Γ' mask g g' l x
    old new marked F hκ τ tags
  dsimp only at hbound
  simp only [hk, and_true] at hbound
  have hnorm : ‖addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x‖ = ‖N‖ * ‖birth‖ :=
    addr.norm_wickFactor_eq_integratedMark (D := D) H H' Γ Γ' mask g g' l x
  rw [← ofReal_norm, hnorm] at hbound
  let line := ENNReal.ofReal (‖N‖ * ‖birth‖) *
    ∏ p, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) p).1
      (wickLineSites h.2.val (Prod.snd ∘ z) p).2))
  refine hbound.trans_eq (congrArg (line * ·) ?_)
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro i _
  let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
  exact congrArg (cover * ·) (addr.cutoffMass_covarianceRequests_eq_unmarked (D := D) H H' Γ Γ'
    mask l x i k hk old new marked _ F (w (fun ts => i = p → tag ts)))

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
