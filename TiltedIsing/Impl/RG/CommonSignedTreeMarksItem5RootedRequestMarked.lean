-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSourcePins

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestEnvelope

/-! # Normalization of the selected positive request in the original branch -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5RemainderSlot (trimOccurrenceMass)

/-- The inherited marked child with a nonempty allocated word uses the
predecessor envelope at exactly its child's relative label. Its product
factor carries the incoming engineering and jet weight separately, so
the marked mass can be summed over the ordered allocations once. -/
theorem rootedRequestMass_marked_env_of_predecessor {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    {o f : ℕ} (ho : (item5AllocationSlots v.2.1 k).length = o + 1)
    (hf : (d.family.words k).length = f + 2)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b : ℝ) (hb : 0 ≤ b) :
    let A := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    let s := infraredScale D.shell j
    let p := item5BranchChildSourceSlot d.family pivot v.2.1 k ho hf (v.2.2.2.2.1 k)
    let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
      s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
    let H : Hist j := fun i => X.history i.val
    ∀ (B : (Σ z : Item5RelativeSourceSlot o, (A (z.atAnchor 0)).Ix) → ENNReal),
      (∀ u a, item5RelativeOccurrenceRow A (T o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s u a ≤ B a) →
      Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ k keep u a)
        (‖(1 + KernelChart.z H)⁻¹ ^ ((f + 2) / 2)‖ₑ * ∑' i : (A (p.atAnchor 0)).Ix, B ⟨p, i⟩) := by
  intro A T s p e H B hB
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  obtain ⟨C, hC, hsum⟩ := rootedRequest_inheritedSource_envelope_of_predecessor
    X Y j d pivot v k hk hh hΓ ho hf F w κ b s s B hB
  refine ⟨C, fun u i => ?_, hsum.le⟩
  let q := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let addr := item5BranchAddressAt v.2.1 q v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  let l := Prod.fst ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ q.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let y := item5BranchChildSourceAnchor v.2.1 k ho (v.2.2.2.2.1 k).2
    (item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 k)
  let S := item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 k
  let E (p : Item5RemainderSlot) := ENNReal.ofReal (b ^ p.degree / p.degree.factorial *
    s ^ (-engineeringDimension p.degree p.word.length) * s ^ jetWordOrder p.legs)
  have hS : S = p.atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
      v.2.2.2.2.1 v.2.2.2.2.2 k).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family pivot v.2.1 k ho hf u
        v.2.2.2.2.1 v.2.2.2.2.2)
  have he : E S = e := by
    rw [hS]
    have hf' : p.1 = f := rfl
    simp only [E, e, Item5RelativeSourceSlot.atAnchor, List.length_ofFn, hf']
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw := item5_rootedBranch_positiveChild_weight_eq d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 k ho hf κ b s s hb hs
  let cover (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
    (item5ChildSites d.family s (Prod.snd ∘ z)
      (anchor ∘ (List.ofFn q.2.val).get) addr.1 k)))
  have hw' : p.weight κ b s s y = E S * cover q.1 := hw
  have hfields : jetKernelOneStepOccurrences addr.2.2.1 l x = q.1 :=
    @placement_fields d.pairs d.external m u q
  let R := rootedRequestFamily X Y j d pivot v u k
  let a := rootedRequestEquiv X Y j d pivot v u k i
  have hmass : rootedRequestMass X Y j d pivot v F κ τ k keep u i =
      cover q.1 * trimOccurrenceMass R F w 1 a :=
    congrArg (fun z => cover z * trimOccurrenceMass R F w 1 a) hfields
  have hterms : trimOccurrenceMass R F w (p.weight κ b s s y) a =
      p.weight κ b s s y * trimOccurrenceMass R F w 1 a := by
    unfold trimOccurrenceMass
    split_ifs <;> simp only [one_mul, mul_zero]
  have hmeasure := hC u i
  change e * rootedRequestMass X Y j d pivot v F κ τ k keep u i ≤ C i
  rw [hmass, ← he, ← mul_assoc, ← hw', ← hterms]
  exact hmeasure

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
