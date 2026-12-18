-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFactor

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel

/-! # The primitive signed channel at an untouched branch -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

variable {D : KernelChart} {r q n j m : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- Attach a child label for the purpose of applying the complete
channel estimate. The scalar factor still uses the same Wick history. -/
def withChildLabel (addr : Item5CenteredUnmarkedAddress a e) (k : Fin (r + 1)) :
    Item5CenteredAddress a e :=
  ⟨addr.1, addr.2.1, addr.2.2.1, addr.2.2.2, .inl k⟩

/-- At the same primitive data, the scalar part of an inherited child
label is exactly the untouched signed Wick factor. -/
theorem wickFactor_withChildLabel (addr : Item5CenteredUnmarkedAddress a e)
    (k : Fin (r + 1)) (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (addr.withChildLabel k).wickFactor (D := D) H H Γ Γ mask g g l x =
      addr.wickFactor (D := D) H Γ mask g l x :=
  (addr.withChildLabel k).wickFactor_inherited_eq_channel (D := D) H H Γ Γ mask g g l x k rfl

/-- For an untouched child before the auxiliary label, the original
local value and recursive slot are the new-side sibling requests at
the same primitive data. The slot, coefficient and list index agree. -/
theorem childRequests_withChildLabel_of_lt (addr : Item5CenteredUnmarkedAddress a e)
    (k i : Fin (r + 1)) (hi : i < k) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (addr.withChildLabel k).childRequests (D := D) H H Γ Γ mask l x i =
      (addr.childRequests (D := D) H Γ mask l x i).map
        (fun a => match a with
          | .oldRemainder s w => .newRemainder s w
          | other => other) := by
  have hne := ne_of_lt hi
  simp only [Item5CenteredAddress.childRequests, withChildLabel, hi, hne, ite_false, ite_true,
    childRequests, List.map_cons, List.map_nil]
  rfl

/-- For an untouched child after the auxiliary label, the original
two requests agree directly with the old-side sibling requests. -/
theorem childRequests_withChildLabel_of_gt (addr : Item5CenteredUnmarkedAddress a e)
    (k i : Fin (r + 1)) (hi : k < i) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    (addr.withChildLabel k).childRequests (D := D) H H Γ Γ mask l x i =
      addr.childRequests (D := D) H Γ mask l x i := by
  have hne := ne_of_gt hi
  have hnlt := not_lt_of_ge hi.le
  simp only [Item5CenteredAddress.childRequests, withChildLabel, hne, hnlt, ite_false]
  rfl

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

namespace TiltedIsing.Impl.RG.Packet3

/-- The complete untouched Wick factor obeys the same rooted
recentring identity as the inherited child scalar factor. The entire
signed channel is evaluated before its modulus. -/
theorem item5_rootedBranch_norm_untouchedWickFactor_mul_weight_eq
    {r q n m j : ℕ} {D : KernelChart}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (h : ChannelIx a) (c : Fin (r + 1) → Item5InputComponent)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : JetKernelOneStepPairingData D.p) (κ s : ℝ) :
    let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
    let p₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let v : Item5CenteredUnmarkedAddress a (List.ofFn p.2.val) :=
      ⟨fun k => owner (Fin.cast List.length_ofFn k), h, p.1 ∘ Fin.castAdd n, fun i _ => c i⟩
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
    ‖v.wickFactor (D := D) H Γ mask g.value l y‖ * weight p.1 =
      ‖normalizer‖ * (‖channel‖ * weight p₀) := by
  intro p p₀ v l y L normalizer weight channel
  rw [← v.wickFactor_withChildLabel 0 H Γ mask g.value l y]
  exact item5_rootedBranch_norm_inheritedWickFactor_mul_weight_eq
    pivot owner u z x h c 0 H Γ mask g κ s

end TiltedIsing.Impl.RG.Packet3
