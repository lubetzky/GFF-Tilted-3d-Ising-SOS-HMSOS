-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsWindows

/-! # Simultaneous re-anchoring of a complete finite Wick address -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Translation of the centers of a complete Wick label is bijective. -/
@[expose] def item5TranslateCenters (N : ℕ) (t : Pt) :
    (Fin N → JetLeg × Pt) ≃ (Fin N → JetLeg × Pt) :=
  Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl JetLeg) (Equiv.addRight t)

private theorem item5TranslateCenters_apply {N : ℕ} (t : Pt)
    (z : Fin N → JetLeg × Pt) (i : Fin N) :
    item5TranslateCenters N t z i = ((z i).1, (z i).2 + t) := rfl

private theorem item5Occurrences_translate {q n : ℕ}
    (z : Fin (q + q) → JetLeg × Pt) (a : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    jetKernelOneStepOccurrences (item5TranslateCenters (q + q) t z) a (fun i => x i + t) =
      item5TranslateCenters (q + q + n) t (jetKernelOneStepOccurrences z a x) := by
  funext i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i <;>
    simp only [jetKernelOneStepOccurrences, item5TranslateCenters_apply,
      Fin.append_left, Fin.append_right]

namespace Item5CenteredAddress

variable {r q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
  {e : SourceWord}

/-- Shift the labeled centers, keeping the allocations, components and
distinguished Wick occurrence. -/
@[expose] def translate (t : Pt) (i : Item5CenteredAddress a e) : Item5CenteredAddress a e :=
  ⟨i.1, i.2.1, item5TranslateCenters (q + q) t i.2.2.1, i.2.2.2⟩

/-- The translated row is selected by the translated center window.
The complete sine fibre and the allocation restrictions are unchanged. -/
theorem translate_mem_window (t : Pt) (i : Item5CenteredAddress a e)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (S : SourceWord → Finset Item5InputComponent) :
    i.translate t ∈ window (Z.image (item5TranslateCenters (q + q) t)) S ↔ i ∈ window Z S := by
  classical
  simp only [mem_window, selected]
  change ((item5TranslateCenters (q + q) t) i.2.2.1 ∈
    Z.image (item5TranslateCenters (q + q) t) ∧ _) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, he⟩, h⟩
    exact ⟨(item5TranslateCenters (q + q) t).injective he ▸ hz, h⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨i.2.2.1, hz, rfl⟩, h⟩

/-- Every child's ordered placement shifts by the same displacement
when its selected centers and the retained output are re-anchored. -/
theorem translate_childSlot_positions (t : Pt) (i : Item5CenteredAddress a e)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (k : Fin (r + 1)) :
    ((i.translate t).childSlot l (fun v => x v + t) k).positions =
      fun b => (i.childSlot l x k).positions b + t := by
  simp only [childSlot, translate]
  rw [item5Occurrences_translate]
  rfl

end Item5CenteredAddress

namespace Item5FieldRootAddress

variable {n : ℕ} {e : SourceWord}

/-- Translating the actual finite field address preserves selection on
its common relative lattice cutoff. -/
theorem translate_mem_window (D : KernelChart) (j : ℕ) (F : LatticeWindow)
    (x : Fin n → Pt) (t : Pt) (i : Item5FieldRootAddress n e) :
    (⟨i.1, i.2.translate t⟩ : Item5FieldRootAddress n e) ∈
        window D j F (fun v => x v + t) ↔ i ∈ window D j F x := by
  classical
  rw [window, window, Finset.mem_sigma, Finset.mem_sigma]
  let y (k : Fin i.1.datum.external) := x (Fin.cast i.1.external_eq k)
  change (_ ∧ i.2.translate t ∈ Item5CenteredAddress.window
    (F.internalAt (fun k => y k + t) i.1.datum.pairs) (Item5CenteredState.selection D j)) ↔ _
  rw [internalAt_translate]
  exact and_congr_right fun _ =>
    i.2.translate_mem_window t (F.internalAt y i.1.datum.pairs) (Item5CenteredState.selection D j)

end Item5FieldRootAddress

end TiltedIsing.Impl.RG.Packet3
