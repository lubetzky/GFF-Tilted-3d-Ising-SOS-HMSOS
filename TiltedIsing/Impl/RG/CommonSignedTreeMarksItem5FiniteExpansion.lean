-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveWick

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Substitution of finite coefficient expansions at centered Wick marks -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A finite signed coefficient expansion indexed by occurrences.
Equal values at different addresses have separate contributions. -/
structure Item5FiniteExpansion where
  Ix : Type
  window : Finset Ix
  coefficient : Ix → ℂ

namespace Item5FiniteExpansion

/-- The signed evaluation of the selected addresses. -/
noncomputable def value (E : Item5FiniteExpansion) : ℂ :=
  ∑ i ∈ E.window, E.coefficient i

/-- A coefficient without recursive operands. -/
def single (z : ℂ) : Item5FiniteExpansion :=
  ⟨Unit, Finset.univ, fun _ => z⟩

/-- Retain the selected addresses when applying a scalar projection weight. -/
noncomputable def scale (z : ℂ) (E : Item5FiniteExpansion) : Item5FiniteExpansion :=
  ⟨E.Ix, E.window, fun i => z * E.coefficient i⟩

/-- Each inner address retains its original outer occurrence. -/
noncomputable def bind {ι : Type} (s : Finset ι)
    (E : ι → Item5FiniteExpansion) : Item5FiniteExpansion :=
  ⟨Σ i, (E i).Ix, s.sigma (fun i => (E i).window), fun i => (E i.1).coefficient i.2⟩

/-- Independent ordered children select one occurrence each. -/
noncomputable def product {ι : Type} [Fintype ι]
    (E : ι → Item5FiniteExpansion) : Item5FiniteExpansion := by
  classical
  exact ⟨∀ i, (E i).Ix, Fintype.piFinset (fun i => (E i).window),
    fun f => ∏ i, (E i).coefficient (f i)⟩

@[simp] theorem value_single (z : ℂ) : (single z).value = z := by
  simp [value, single]

@[simp] theorem value_scale (z : ℂ) (E : Item5FiniteExpansion) :
    (scale z E).value = z * E.value := by
  simp only [value, scale, Finset.mul_sum]

@[simp] theorem value_bind {ι : Type} (s : Finset ι) (E : ι → Item5FiniteExpansion) :
    (bind s E).value = ∑ i ∈ s, (E i).value := by
  simp only [value, bind, Finset.sum_sigma]

@[simp] theorem value_product {ι : Type} [Fintype ι] (E : ι → Item5FiniteExpansion) :
    (product E).value = ∏ i, (E i).value := by
  classical
  unfold value product
  exact (Finset.prod_univ_sum (fun i => (E i).window) (fun i => (E i).coefficient)).symm

end Item5FiniteExpansion

namespace Item5ChildRequest

/-- Substitute an earlier coefficient expansion at exactly the original slot. -/
noncomputable def expand (old new marked : Item5RemainderSlot → Item5FiniteExpansion) :
    Item5ChildRequest → Item5FiniteExpansion
  | .localTerm z => .single z
  | .oldRemainder slot z => .scale z (old slot)
  | .newRemainder slot z => .scale z (new slot)
  | .markedRemainder slot z => .scale z (marked slot)

@[simp] theorem value_expand (old new marked : Item5RemainderSlot → Item5FiniteExpansion)
    (q : Item5ChildRequest) :
    (q.expand old new marked).value =
      q.eval (fun s => (old s).value) (fun s => (new s).value) (fun s => (marked s).value) := by
  cases q <;> simp only [expand, eval, Item5FiniteExpansion.value_scale,
    Item5FiniteExpansion.value_single]

/-- The request number stays in the expanded address, even when two requests
have the same slot and weight. -/
noncomputable def expandList (old new marked : Item5RemainderSlot → Item5FiniteExpansion)
    (qs : List Item5ChildRequest) : Item5FiniteExpansion :=
  .bind (Finset.univ : Finset (Fin qs.length)) fun i => (qs.get i).expand old new marked

@[simp] theorem value_expandList (old new marked : Item5RemainderSlot → Item5FiniteExpansion)
    (qs : List Item5ChildRequest) :
    (expandList old new marked qs).value =
      (qs.map (eval (fun s => (old s).value) (fun s => (new s).value)
        (fun s => (marked s).value))).sum := by
  simp only [expandList, Item5FiniteExpansion.value_bind, value_expand]
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map qs _

end Item5ChildRequest

namespace Item5CenteredAddress

variable {r q n : ℕ}
variable {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
variable {D : KernelChart} {j : ℕ}

/-- Expand every child of one complete Wick address. Its centered sine
fibres stay inside the scalar multiplying the Cartesian product. -/
noncomputable def expandChildren (addr : Item5CenteredAddress a e) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5FiniteExpansion) : Item5FiniteExpansion :=
  .scale (addr.wickFactor (D := D) H H' Γ Γ' mask g g' l x) (.product fun i =>
    Item5ChildRequest.expandList old new marked (addr.childRequests (D := D) H H' Γ Γ' mask l x i))

/-- Reassembly after substitution of all earlier signed coefficients. -/
theorem value_expandChildren
    (addr : Item5CenteredAddress a e) (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5FiniteExpansion)
    (ho : ∀ s, (old s).value = s.read V) (hn : ∀ s, (new s).value = s.read W)
    (hm : ∀ s, (marked s).value = s.read W - s.read V) :
    (addr.expandChildren (D := D) H H' Γ Γ' mask g g' l x old new marked).value =
      addr.coefficient mask g g' (fun f _ => V.component H Γ f)
        (fun f _ => W.component H' Γ' f) l x := by
  simp only [expandChildren, Item5FiniteExpansion.value_scale, Item5FiniteExpansion.value_product,
    Item5ChildRequest.value_expandList, ho, hn, hm]
  exact (addr.coefficient_eq_wickFactor_mul_requests V W H H' Γ Γ' mask g g' l x).symm

end Item5CenteredAddress

end TiltedIsing.Impl.RG.Packet3
