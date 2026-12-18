-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedOrdinaryEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceCutoff

/-! # The ordinary recursive part of a fresh covariance birth -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A line or cofactor birth with an empty allocation uses the
new-side ordinary predecessor. Its recursive contribution has a
uniform envelope over field placements. The local term remains
at the current shell with its original tag. -/
theorem item5_rootedBranch_covarianceEmptyChild_le_of_mass
    {D : KernelChart} {r q n m j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = []) (hdegree : 2 ≤ (a.words i).length)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) (κ b : ℝ) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let new := Y.addressRemainder j
    let N := ‖(1 + KernelChart.z H')⁻¹ ^ ((a.words i).length / 2)‖ₑ
    Item5OrdinaryRow.mass (fun p => (new p.slot).cutoffMass F w) κ b s s ≤ cap →
    ∃ B : Item5ChildAllocation (L := JetLeg) a pivot owner i → ENNReal,
      (∑' y, B y) ≤ N * cap ∧
      ∀ (u : Pt) (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
        (k : Fin h.1.val.toList.length ⊕
          (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))),
        let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
        let v := item5BranchAddressAt owner p h c (.inr k)
        let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
        let y := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
        let S := item5RootedBranchChildRequest a pivot owner u z x i
        let site := if j = 0 then none else some j
        let L := (Item5CenteredState.localState D).childPart H' Γ' S.word (c i) a mask i
          (jetKernelOneStepOccurrences v.2.2.1 l y) (.inr ())
        let A := Item5ChildRequest.addressList (X.addressRemainder j) new
          (X.addressRemainderChange Y j) site (v.childRequests (D := D) H H' Γ Γ' mask l y i)
        let localRow := Item5ChildRequest.addressFamily (X.addressRemainder j) new
          (X.addressRemainderChange Y j) site (.localTerm L)
        let engineering := ENNReal.ofReal (b ^ S.degree / S.degree.factorial *
          s ^ (-engineeringDimension S.degree S.word.length) * s ^ jetWordOrder S.legs)
        let cover := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
          (item5ChildSites a s (Prod.snd ∘ p.1) (anchor ∘ (List.ofFn p.2.val).get) v.1 i)))
        engineering * (cover * A.cutoffMass F w) ≤
          engineering * (cover * localRow.cutoffMass F w) + B (z i) := by
  classical
  intro s w new N hmass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨B, hsum, hB⟩ := item5_rootedBranch_emptyOrdinary_envelope_of_mass a pivot owner i
    hi hdegree (fun p => (new p).cutoffMass F w)
    (fun _ l x v => Y.addressRemainder_ordinary_recenter j F τ keep l x v) κ b s hs hmass
  refine ⟨fun y => N * B y, ?_, ?_⟩
  · rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum N
  · intro u z x k p v l y S site L A localRow engineering cover
    let ζ := if c i = .regular ∧ mask i S.legs then (1 + KernelChart.z H')⁻¹ ^ (S.degree / 2) else 0
    have hr : v.childRequests (D := D) H H' Γ Γ' mask l y i =
        [.localTerm L, .newRemainder S ζ] :=
      item5_rootedBranch_covarianceChildRequests (D := D) pivot owner u z x h c i k H H' Γ Γ' mask
    have hA : A.cutoffMass F w = localRow.cutoffMass F w + ‖ζ‖ₑ * (new S).cutoffMass F w := by
      unfold A
      rw [hr, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
      let req : List Item5ChildRequest := [.localTerm L, .newRemainder S ζ]
      let B (k : Fin 2) := Item5ChildRequest.addressFamily (X.addressRemainder j) new
        (X.addressRemainderChange Y j) site (req.get k)
      change (∑ k : Fin 2, (B k).cutoffMass F w) = _
      have h₀ : B 0 = localRow := rfl
      have h₁ : B 1 = (new S).scale ζ := by
        unfold B
        cases site <;> rfl
      rw [Fin.sum_univ_two, h₀, h₁, Item5AddressFamily.cutoffMass_scale]
    have hN : ‖ζ‖ₑ ≤ N := by
      unfold ζ
      split
      · exact le_rfl
      · rw [enorm_zero]
        exact zero_le
    have hout : engineering * (cover * (new S).cutoffMass F w) ≤ B (z i) := hB u z x
    rw [hA, mul_add, mul_add]
    refine add_le_add le_rfl ?_
    calc
      _ = ‖ζ‖ₑ * (engineering * (cover * (new S).cutoffMass F w)) := by ac_rfl
      _ ≤ N * B (z i) := mul_le_mul' hN hout

end TiltedIsing.Impl.RG.Packet3
