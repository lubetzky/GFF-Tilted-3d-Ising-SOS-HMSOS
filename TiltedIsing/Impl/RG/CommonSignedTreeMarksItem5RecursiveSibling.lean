-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredUnmarkedAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteExpansion

import Mathlib.Tactic

/-! # Recursive substitution at unchanged siblings of a centered mark -/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress

variable {r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
variable {D : KernelChart} {j : ℕ}

/-- The centered input slot is independent of the Wick mark. -/
def childSlot (addr : Item5CenteredUnmarkedAddress a e)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) : Item5RemainderSlot :=
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  ⟨subword e addr.1 i, (a.words i).length,
    fun k => (z ((a.words i).get k)).1, fun k => (z ((a.words i).get k)).2⟩

/-- The unchanged child leaves its local part at this vertex and requests
its regular part at the earlier remainder slot. -/
noncomputable def childRequests (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) : List Item5ChildRequest :=
  let s := addr.childSlot l x i
  let c := addr.2.2.2 i (Finset.mem_univ i)
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  [.localTerm ((Item5CenteredState.localState D).childPart H Γ s.word c a mask i z (.inr ())),
    .oldRemainder s (if c = .regular ∧ mask i (fun k => (z ((a.words i).get k)).1)
      then (1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2) else 0)]

private theorem sum_childRequests (addr : Item5CenteredUnmarkedAddress a e)
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let c := addr.2.2.2 i (Finset.mem_univ i)
    ((addr.childRequests (D := D) H Γ mask l x i).map
      (Item5ChildRequest.eval (fun s => s.read V) (fun _ => 0) (fun _ => 0))).sum =
      (item5CenteredChild a mask (V.component H Γ (subword e addr.1 i) c) i z).2 := by
  intro z c
  calc
    _ = V.childPart H Γ (subword e addr.1 i) c a mask i z (.inr ()) +
        V.childPart H Γ (subword e addr.1 i) c a mask i z (.inl ()) := by
      simp only [childRequests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Item5ChildRequest.eval, Item5CenteredState.childPart, childSlot,
        Item5RemainderSlot.read, add_zero, c, z]
      split_ifs <;> simp only [zero_mul]
    _ = _ := by
      rw [add_comm, ← Fintype.sum_unique (fun _ : Unit =>
        V.childPart H Γ (subword e addr.1 i) c a mask i z (.inl ())),
        ← Fintype.sum_unique (fun _ : Unit =>
        V.childPart H Γ (subword e addr.1 i) c a mask i z (.inr ())),
        ← Fintype.sum_sum_type]
      exact V.sum_childPart H Γ (subword e addr.1 i) c a mask i z

/-- Coefficient independent of all recursive operands. The whole sine fibre
is evaluated in each displaced line or residual matrix entry. -/
noncomputable def wickFactor (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) : ℂ :=
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let L i := ((Item5CenteredState.localState D).component H Γ
    (subword e addr.1 i) (addr.2.2.2 i (Finset.mem_univ i)))
  let C := item5CenteredCovariance g (fun i => (item5CenteredChild a mask (L i) i z).1) z
  (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a * (∏ i, ((subword e addr.1 i).length.factorial : ℂ)) *
    renormalizedVertexBBFChannel a C addr.2.1.1.val addr.2.1.2.val

/-- Replace every earlier coefficient independently at one unchanged Wick row. -/
noncomputable def expandChildren (addr : Item5CenteredUnmarkedAddress a e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5FiniteExpansion) : Item5FiniteExpansion :=
  .scale (addr.wickFactor (D := D) H Γ mask g l x) (.product fun i =>
    Item5ChildRequest.expandList earlier (fun _ => .single 0) (fun _ => .single 0)
      (addr.childRequests (D := D) H Γ mask l x i))

/-- The unchanged coefficient reassembles after recursive substitution,
with its allocation factorial and occurrence multiplicity. -/
theorem value_expandChildren (addr : Item5CenteredUnmarkedAddress a e)
    (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (earlier : Item5RemainderSlot → Item5FiniteExpansion)
    (he : ∀ s, (earlier s).value = s.read V) :
    (addr.expandChildren (D := D) H Γ mask g l x earlier).value =
      addr.coefficient mask g (fun f _ => V.component H Γ f) l x := by
  let z := jetKernelOneStepOccurrences addr.2.2.1 l x
  let U (K : Item5CenteredState D) (i : Fin (r + 1)) :=
    K.component H Γ (subword e addr.1 i) (addr.2.2.2 i (Finset.mem_univ i))
  have hAxis (i : Fin (r + 1)) :
      (item5CenteredChild a mask (U V i) i z).1 =
        (item5CenteredChild a mask (U (Item5CenteredState.localState D) i) i z).1 := by
    apply item5_centeredChild_orientation_congr
    exact V.component_slopeTag_eq _ H H Γ Γ _ _
  simp only [expandChildren, Item5FiniteExpansion.value_scale, Item5FiniteExpansion.value_product,
    Item5ChildRequest.value_expandList, Item5FiniteExpansion.value_single, he,
    addr.sum_childRequests V H Γ mask l x, coefficient, item5CenteredRow, wickFactor]
  simp only [U, z] at hAxis
  simp only [hAxis]
  ring

end TiltedIsing.Impl.RG.Packet3.Item5CenteredUnmarkedAddress
