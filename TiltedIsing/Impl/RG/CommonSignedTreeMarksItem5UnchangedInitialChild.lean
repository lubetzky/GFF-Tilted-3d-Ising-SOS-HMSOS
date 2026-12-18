-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchEmptyEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPositiveColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEndpointEmpty

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPositiveMajorant

/-! # The actual untouched child requests at shell zero -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The source local is inserted only at positive shells. -/
theorem Item5PrimitivePrefix.prepared_positiveLocal_zero {D : KernelChart}
    (X : Item5PrimitivePrefix D) (p : Item5RemainderSlot) (hp : p.word ≠ []) :
    (Item5CenteredState.localState D).prepared (fun k : Fin 1 => X.history k.val)
      (X.source 0) p.word p.degree p.legs p.positions = 0 := by
  rcases p with ⟨_ | ⟨e, _ | ⟨f, fs⟩⟩, n, a, x⟩
  · exact (hp rfl).elim
  · simp only [Item5CenteredState.prepared_singleton_localState, ite_true]
  · simp [Item5CenteredState.prepared, Item5CenteredState.localState, KernelChart.sourceInput,
      sourceRGRawNormalize, sourceRGRawAdd]

namespace Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (initialEndpointEmptySlice)

variable {D : KernelChart} {r m : ℕ}

/-- The shell-zero ordinary child inherits its original endpoint tag and
its field-pinned color slice. -/
theorem rootedRequestMass_initial_empty_env_of_regular
    (X : Item5PrimitivePrefix D) (hz : (X.history 0).2 = 0)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (hi : item5AllocationSlots owner i = []) (c : Fin (r + 2) → Item5InputComponent)
    (hc : c i = .regular) (F : Item5Cutoff) (κ b τ : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) :
    let a := d.family
    let Z k := Item5ChildAllocation (L := JetLeg) a pivot owner k
    let s := infraredScale D.shell 0
    let g := sineBranchDegreeWeight b s (a.words i).length
    ∃ U : Z i → ENNReal,
      (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        initialEndpointEmptySlice X X k i F κ τ b keep (d.degree i) l else 0) ∧
      ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
        (z : ∀ k, Z k) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let α k := (jetKernelOneStepRelativeOccurrence a pivot (fun k => (z k).1) k).1
        let v : Item5UntouchedRootedLabel a m pivot := ⟨π, owner, h, c, z, x⟩
        let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
        Env (fun u p => e * rootedRequestMass X 0 d pivot v F κ τ i keep u p) (U (z i)) := by
  intro a Z s g
  obtain ⟨U, hsum, hrow⟩ := Item5BranchPlacementLabel.rootedRequestMass_zero_emptyEndpoint_env_and_colorSum
    X X rfl rfl hz d pivot owner k i hi c hc F κ b τ hb keep
  refine ⟨U, hsum, ?_⟩
  intro π h z x α v e
  refine ⟨fun p => e * rootedRequestMass X 0 d pivot v F κ τ i keep 0 p, ?_, ?_⟩
  · intro u p
    exact (congrArg (e * ·) (rootedRequestMass_empty_eq_zeroAnchor X 0 d pivot
      v i hi F κ τ keep u p)).le
  · rw [ENNReal.tsum_mul_left, rootedRequestMass_tsum_eq_diagonalSibling X 0 d pivot
      π owner h c z x k i hik F κ τ keep 0, ← ENNReal.tsum_mul_left]
    exact (hrow π h z x).tsum_le 0

/-- The shell-zero positive child uses the paid initial endpoint at its own
source pin. Its majorant has no running-local contribution. -/
theorem rootedRequestMass_initial_positive_of_endpointMass
    (X : Item5PrimitivePrefix D) (hX : SourceTranslation D.p X.initial)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2)) {o : ℕ}
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    {κ κWide τ b ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hwide : κ + 12 * τ ≤ κWide) {C : ENNReal}
    (hC : item5EndpointMass (Item5Expansion.positiveWords X.initial) κWide b
      (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    let ζ := 1 + KernelChart.z (fun k : Fin 1 => X.history k.val)
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' p, B p) ≤ (if keep [] then C / ENNReal.ofReal (ρ ^ (o + 1)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length)
        (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular)
        (z : ∀ t, Item5ChildAllocation (L := JetLeg) d.family pivot owner t)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let f := d.degree i
        let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X 0 d pivot v F κ τ i keep u a)
          (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0)) := by
  intro s ζ
  obtain ⟨A, hA, hsum⟩ := X.initialSourceOccurrence_env_of_endpointMass hX hκ hb hρ hτ hwide o F keep hC
  let B (p : Item5RelativeSourceSlot o) := ∑' a : (X.addressRemainder 0 (p.atAnchor 0)).Ix, A ⟨p, a⟩
  refine ⟨B, ?_, ?_⟩
  · rw [show (∑' p, B p) = ∑' v, A v from (ENNReal.tsum_sigma' A).symm]
    exact hsum
  · intro d pivot π h c hc z x f v p e
    by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
    · rw [ite_eq_left hm]
      have hlocal (u : Pt) (r : Item5RelativeSourceSlot o) : let p := r.atAnchor u
          r.weight κ b s s u * ‖(Item5CenteredState.localState D).prepared
            (fun k : Fin 1 => X.history k.val) (X.source 0) p.word p.degree p.legs p.positions‖ₑ ≤ 0 := by
        intro p
        have hp : p.word ≠ [] := by
          intro he
          have hlen : p.word.length = o + 1 := List.length_ofFn
          rw [he, List.length_nil] at hlen
          exact Nat.succ_ne_zero o hlen.symm
        simp only [X.prepared_positiveLocal_zero p hp, enorm_zero, mul_zero, le_rfl]
      have hrow := rootedRequestMass_positive_env_of_labelMajorants X 0 d pivot owner i ho
        (d.length i) F τ keep κ b hb (fun _ => 0) A hlocal hA π h c hc z x
      simp only [ite_self, zero_add] at hrow
      exact hrow
    · refine ⟨fun _ => 0, fun u a => ?_, by simp [hm]⟩
      exact (mul_eq_zero.mpr (Or.inr (rootedRequestMass_positive_eq_zero_of_mask
        X 0 d pivot owner i ho π h c hc z x hm F κ τ keep u a))).le

end Item5UntouchedRootedLabel
end TiltedIsing.Impl.RG.Packet3
