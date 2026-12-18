-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceCovarianceCheck
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredUnmarkedAddress

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceCovarianceCheck

/-! # Common cutoff selection for translated untouched source children -/

public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_mem_unmarkedWindow {r q n : ℕ}
    {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (S : SourceWord → Finset Item5InputComponent)
    (i : Item5CenteredUnmarkedAddress d e) :
    i ∈ Item5CenteredUnmarkedAddress.window Z S ↔ i.2.2.1 ∈ Z ∧
      ∀ k, i.2.2.2 k (Finset.mem_univ k) ∈ S (subword e i.1 k) := by
  rcases i with ⟨owner, ch, z, component⟩
  simp only [Item5CenteredUnmarkedAddress.window, Finset.mem_sigma, Finset.mem_univ, true_and]
  refine (Finset.mem_product (p := (z, component))).trans (and_congr_right fun _ => ?_)
  rw [Finset.mem_pi]
  exact ⟨fun h k => h k (Finset.mem_univ k), fun h k _ => h k⟩

/-- At an unchanged field row, translating the ordered edges and
the field centers preserves selection on the same relative cutoff.
This is the unmarked counterpart of the marked-window comparison. -/
theorem Item5UnmarkedFieldAddress.translate_sources_mem_window
    {n : ℕ} {e : SourceWord} (D : KernelChart) (j : ℕ) (F : LatticeWindow)
    (x : Fin n → Pt) (t : Pt) (i : Item5UnmarkedFieldAddress n e) :
    let shift := fun f : CoefficientRgEdge => item5SourceAt (anchor f + t) f.2
    let a := i.2
    let u : Item5UnmarkedFieldAddress n (e.map shift) :=
      ⟨i.1, fun k => a.1 (Fin.cast (List.length_map (as := e) shift) k),
        a.2.1, item5TranslateCenters (i.1.datum.pairs + i.1.datum.pairs) t a.2.2.1, a.2.2.2⟩
    u ∈ window D j F (fun k => x k + t) ↔ i ∈ window D j F x := by
  intro shift a u
  rw [window, window, Finset.mem_sigma, Finset.mem_sigma]
  apply and_congr_right
  intro _
  let d := i.1.datum
  let y (k : Fin d.external) := x (Fin.cast i.1.external_eq k)
  let Z := F.internalAt y d.pairs
  let c := item5TranslateCenters (d.pairs + d.pairs) t
  change u.2 ∈ Item5CenteredUnmarkedAddress.window
      (F.internalAt (fun k => y k + t) d.pairs) (Item5CenteredState.selection D j) ↔
    a ∈ Item5CenteredUnmarkedAddress.window Z (Item5CenteredState.selection D j)
  rw [internalAt_translate]
  change u.2 ∈ Item5CenteredUnmarkedAddress.window (Z.image c) (Item5CenteredState.selection D j) ↔
    a ∈ Item5CenteredUnmarkedAddress.window Z (Item5CenteredState.selection D j)
  have hv := item5_mem_unmarkedWindow (r := i.1.siblings) (q := d.pairs) (n := d.external)
    (d := d.family) (e := e.map shift) (Z.image c) (Item5CenteredState.selection D j) u.2
  have ha := item5_mem_unmarkedWindow (r := i.1.siblings) (q := d.pairs) (n := d.external)
    (d := d.family) (e := e) Z (Item5CenteredState.selection D j) a
  refine hv.trans (Iff.trans ?_ ha.symm)
  simp only [u, allocated_map, Item5CenteredState.selection, List.map_eq_nil_iff]
  refine and_congr ?_ Iff.rfl
  change c a.2.2.1 ∈ Z.image c ↔ a.2.2.1 ∈ Z
  rw [Finset.mem_image]
  constructor
  · rintro ⟨z, hz, he⟩
    exact c.injective he ▸ hz
  · exact fun hz => ⟨_, hz, rfl⟩

end TiltedIsing.Impl.RG.Packet3
