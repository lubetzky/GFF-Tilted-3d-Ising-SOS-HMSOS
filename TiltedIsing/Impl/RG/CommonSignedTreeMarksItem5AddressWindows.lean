-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffDirected

/-! # Monotonicity of the complete Wick and trim windows -/

@[expose] public section

open scoped BigOperators
namespace TiltedIsing.Impl.RG.Packet3

theorem Item5CenteredAddress.window_subset {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    {Z Z' : Finset (Fin (q + q) → JetLeg × Pt)} (h : Z ⊆ Z')
    (S : SourceWord → Finset Item5InputComponent) :
    Item5CenteredAddress.window (a := a) (e := e) Z S ⊆ Item5CenteredAddress.window (a := a) (e := e) Z' S := by
  intro i hi
  obtain ⟨hz, hc⟩ := (Item5CenteredAddress.mem_window Z S i).mp hi
  exact (Item5CenteredAddress.mem_window Z' S i).mpr ⟨h hz, hc⟩

theorem Item5FieldRootAddress.window_subset {F G : LatticeWindow} (h : F.Included G)
    (D : KernelChart) (j : ℕ) {n : ℕ} {e : SourceWord} (x : Fin n → Pt) :
    Item5FieldRootAddress.window (e := e) D j F x ⊆ Item5FieldRootAddress.window (e := e) D j G x := by
  unfold Item5FieldRootAddress.window
  refine Finset.sigma_mono (Finset.disjSum_mono (h.1 n) (h.2.1 n)) ?_
  exact fun (d : Item5FieldColor n) =>
    let y := fun i : Fin d.datum.external => x (Fin.cast d.external_eq i)
    Item5CenteredAddress.window_subset (a := d.datum.family) (e := e)
      (LatticeWindow.internalAt_subset_of_included h y d.datum.pairs)
      (Item5CenteredState.selection D j)

theorem Item5UnmarkedFieldAddress.window_subset {F G : LatticeWindow} (h : F.Included G)
    (D : KernelChart) (j : ℕ) {n : ℕ} {e : SourceWord} (x : Fin n → Pt) :
    Item5UnmarkedFieldAddress.window (e := e) D j F x ⊆ Item5UnmarkedFieldAddress.window (e := e) D j G x := by
  unfold Item5UnmarkedFieldAddress.window Item5CenteredUnmarkedAddress.window
  exact Finset.sigma_mono (Finset.disjSum_mono (h.1 n) (h.2.1 n)) fun _ =>
    Finset.sigma_mono Finset.Subset.rfl fun _ =>
      Finset.sigma_mono Finset.Subset.rfl fun _ =>
        Finset.product_subset_product_left (LatticeWindow.internalAt_subset_of_included h _ _)

theorem Item5VacuumRootAddress.window_subset {F G : LatticeWindow} (h : F.Included G)
    (D : KernelChart) (j : ℕ) (e : SourceWord) : Item5VacuumRootAddress.window D j F e ⊆ Item5VacuumRootAddress.window D j G e := by
  unfold Item5VacuumRootAddress.window
  exact Finset.sigma_mono h.2.2.1 fun d =>
    Item5CenteredAddress.window_subset (a := d.2.family) (e := e)
      (h.2.2.2 (vacuumPairs d.2)) (Item5CenteredState.selection D j)

theorem Item5BilinearMark.window_subset {F G : Item5Cutoff} (h : F.Included G)
    (D : KernelChart) (j : ℕ) (e : CoefficientRgEdge) :
    Item5BilinearMark.window D j F.1 F.2 e ⊆ Item5BilinearMark.window D j G.1 G.2 e := by
  unfold Item5BilinearMark.window
  exact Finset.sigma_mono h.2.2.2 fun _ => Finset.sigma_mono Finset.Subset.rfl fun _ =>
    Finset.disjSum_mono (Item5FieldRootAddress.window_subset (h.1 j) D j _)
      (Item5UnmarkedFieldAddress.window_subset (h.1 j) D j _)

theorem Item5RemainderSlot.probeWindow_subset {F G : Item5Cutoff} (h : F.Included G)
    (j : ℕ) (s : Item5RemainderSlot) : s.probeWindow F.1 j ⊆ s.probeWindow G.1 j := by
  rcases s with ⟨e, n, a, x⟩
  cases e with
  | nil =>
    unfold Item5RemainderSlot.probeWindow Item5OrdinaryTrimAddress.window Item5OrdinaryRow.window
    exact Finset.disjSum_mono Finset.Subset.rfl
      (Finset.sigma_mono Finset.Subset.rfl fun k => Finset.product_subset_product_right (h.2.1 j k))
  | cons e es =>
    unfold Item5RemainderSlot.probeWindow Item5SourceTrimAddress.window
    by_cases he : es = [] ∧ n = 2
    · simp only [he]
      exact Finset.disjSum_mono Finset.Subset.rfl
        (Finset.product_subset_product_right (Finset.disjSum_mono_right _ (h.2.2.1 j)))
    · simp only [he, ite_false]
      exact Finset.Subset.rfl

end TiltedIsing.Impl.RG.Packet3
