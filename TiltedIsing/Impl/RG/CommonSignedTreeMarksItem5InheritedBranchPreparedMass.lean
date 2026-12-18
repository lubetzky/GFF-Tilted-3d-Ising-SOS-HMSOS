-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass

/-! # Prepared child masses of the actual inherited branch -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5ChildRequest

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- A local zero-source sibling carries the current ordinary endpoint
tag at a positive shell. All sourced siblings and the inherited
child have no extra local tag at this vertex. -/
noncomputable def inheritedLocalSite (j : ℕ) (addr : Item5CenteredAddress a e)
    (k i : Fin (r + 1)) : Option ℕ :=
  if j ≠ 0 ∧ subword e addr.1 i = [] ∧ i ≠ k then some j else none

/-- The predecessor mass of an inherited request at the original word,
label and positions. The selected child uses only the changed remainder.
Each untouched sibling can also contribute its own local request. -/
noncomputable def inheritedPreparedMass (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k i : Fin (r + 1))
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let s := addr.childSlot l x i
  let c := addr.2.2.2.1 i (Finset.mem_univ i)
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let A := if i = k then marked else if i < k then new else old
  let R := if c = .regular ∧ mask i s.legs then
    ‖(1 + KernelChart.z H)⁻¹ ^ (s.degree / 2)‖ₑ *
      (A s).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) else 0
  let tags := (addr.inheritedLocalSite j k i).elim [] (fun t => [some t])
  if i = k then R else
    (if keep tags then ‖(Item5CenteredState.localState D).childPart H Γ s.word c a mask i z (.inr ())‖ₑ
      else 0) + R

/-- Resolve the original cutoff sum over the child's ordered request
list. A local ordinary tag and an old or new recursive occurrence keep
their original weights. -/
theorem cutoffMass_inheritedRequests_eq (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k i : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    (addressList old new marked (addr.inheritedLocalSite j k i)
      (addr.childRequests (D := D) H H Γ Γ mask l x i)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      addr.inheritedPreparedMass (D := D) H Γ mask l x k i old new marked F τ keep := by
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  by_cases hi : i = k
  · subst i
    have hsite : addr.inheritedLocalSite j k k = none := by
      simp [inheritedLocalSite]
    rw [hsite]
    simpa only [inheritedPreparedMass, ite_eq_left rfl, ite_true] using
      addr.cutoffMass_inheritedChild_eq (D := D) H Γ mask l x k hk old new marked F w
  · have hsite : addr.inheritedLocalSite j k i =
        (if j ≠ 0 ∧ subword e addr.1 i = [] then some j else none) := by
      simp [inheritedLocalSite, hi]
    simpa only [inheritedPreparedMass, hi, ite_false, hsite] using
      addr.cutoffMass_inheritedSibling_eq (D := D) H Γ mask l x i k hk hi old new marked F τ keep

/-- On the actual common cutoff, the joined mass of a marked branch is
bounded by the product of prepared predecessor masses, with the tag
charged to one of the actual children. Every current segment is charged
at rate `κ + τ` and the original signed Wick factor is evaluated first. -/
theorem cutoffMass_inheritedBranch_tagged_le_prepared (addr : Item5CenteredAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (k : Fin (r + 1)) (hk : addr.2.2.2.2 = .inl k)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) {κ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ) (tags : Set (Option ℕ)) :
    let s := infraredScale D.shell j
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let h := addr.2.1
    let tag (ts : List (Option ℕ)) := ∃ t ∈ ts, t ∈ tags
    let cover (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (item5ChildSites a s (Prod.snd ∘ z) (anchor ∘ e.get) addr.1 i)))
    let line := ‖addr.wickFactor (D := D) H H Γ Γ mask g g l x‖ₑ *
      ∏ p, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ z) p).1
        (wickLineSites h.2.val (Prod.snd ∘ z) p).2))
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))) *
      (addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ tag) ≤
      line * ∑ p, ∏ i, cover i * addr.inheritedPreparedMass (D := D) H Γ mask l x k i
        old new marked F τ (fun ts => i = p → tag ts) := by
  intro s z h tag cover line
  have hb := addr.cutoffMass_sourceBranch_tagged_le (D := D) H H Γ Γ mask g g l x
    old new marked F hκ τ tags
  dsimp only at hb
  simp only [hk, decide_eq_false_iff_not] at hb
  refine hb.trans_eq (congrArg (line * ·) ?_)
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.prod_congr rfl
  intro i _
  exact congrArg (cover i * ·)
    (addr.cutoffMass_inheritedRequests_eq (D := D) H Γ mask l x k i hk old new marked F τ
      (fun ts => i = p → tag ts))

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
